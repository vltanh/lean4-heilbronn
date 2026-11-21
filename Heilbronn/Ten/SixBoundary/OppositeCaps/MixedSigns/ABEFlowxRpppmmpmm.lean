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

/-! The scalar contradiction of the AB/EF route Rpppmmpmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowx.Rpppmmpmm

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

def facts : List SFact := [Bracket.fact (9,2,7) true, Bracket.fact (2,5,7) false, Bracket.fact (0,4,7) true, Bracket.fact (5,6,2) true, Bracket.fact (4,6,0) false, Bracket.fact (7,8,9) true, Bracket.fact (7,8,5) true, Bracket.fact (4,7,9) false, Bracket.fact (7,2,8) true, Bracket.fact (3,6,9) false, Bracket.fact (7,0,9) false, Bracket.fact (7,0,8) true, Bracket.fact (1,6,8) true, Bracket.fact (6,8,9) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,5,6) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) false, Bracket.fact (1,7,8) false] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRpppmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) false :: Bracket.fact (1,7,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) false hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb17 := (Bracket.fact (7,8,9) true) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (4,7,9) false) :: (Bracket.fact (7,2,8) true) :: (Bracket.fact (3,6,9) false) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (7,0,8) true) :: (Bracket.fact (1,6,8) true) :: tb9
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨3, .hull 5, .central true, .hull 4, false, true⟩, ⟨6, .central true, .hull 2, .central false, false, false⟩, ⟨6, .hull 4, .central false, .hull 3, false, false⟩, ⟨3, .hull 6, .central true, .hull 4, false, true⟩, ⟨6, .hull 6, .central true, .hull 4, false, false⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨6, .hull 5, .central true, .hull 4, false, true⟩]) ht9 (by rfl)
  let tb19 := (Bracket.fact (5,6,2) true) :: (Bracket.fact (4,6,0) false) :: tb17
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨0, .hull 4, .central false, .hull 3, false, false⟩, ⟨1, .central false, .hull 4, .hull 5, false, true⟩]) ht17 (by rfl)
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
  have hf21 : SFact.Holds W (Bracket.fact (9,2,7) true) := by
    apply Bracket.fact_intro (9,2,7) true
    exact p.entry_cap_outside (k := 6) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb22 := (Bracket.fact (9,2,7) true) :: tb21
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    List.forall_mem_cons.mpr ⟨hf21,ht21⟩
  exact ht22

def seeds : List Endpoint := [⟨189, false, (36802063869/55000000000)⟩, ⟨149, false, (219961273/440000000)⟩, ⟨145, false, (419988319/800000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (1724531037/3437500000)⟩, ⟨134, false, (86908937327/100000000000)⟩, ⟨345, false, (821840859/1562500000)⟩, ⟨129, false, (629178210873/1100000000000)⟩, ⟨128, false, (5083934969/6250000000)⟩, ⟨258, false, (378763439841/500000000000)⟩, ⟨125, false, (20645771637/25000000000)⟩, ⟨249, false, (10649824243/12500000000)⟩, ⟨124, false, (5443245371/6250000000)⟩, ⟨245, false, (67949375909/100000000000)⟩, ⟨239, false, (334619/500000)⟩, ⟨235, false, (334619/500000)⟩, ⟨89, false, (3347419181/3906250000)⟩, ⟨58, false, (52937752401/62500000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (181790472973/220000000000)⟩, ⟨38, false, (629311071473/1100000000000)⟩, ⟨13, false, (3177445531/5000000000)⟩, ⟨35, false, (86671/100000)⟩, ⟨34, false, (82442468053/100000000000)⟩, ⟨29, false, (3096001193301/5500000000000)⟩, ⟨28, false, (3100700139201/5500000000000)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (183862098073/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (279/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨568, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (13047290001/100000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (93/1000)⟩, ⟨135, true, (739975193/1562500000)⟩, ⟨349, true, (51072963537/220000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (380011681/800000000)⟩, ⟨345, true, (13329/100000)⟩, ⟨289, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (8584151379/25000000000)⟩, ⟨249, true, (279/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨89, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (197619237/625000000)⟩, ⟨29, true, (279/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hbox : BoundsRpppmm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (36802063869/55000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 1 8 9 true
              [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12])] ((36802063869/55000000000))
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
    cap_seed hs (2,5,8) false (378763439841/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((378763439841/500000000000))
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
    cap_seed hs (2,3,9) true (334619/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((334619/500000))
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
    cap_seed hs (0,8,9) true (3347419181/3906250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((3347419181/3906250000))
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
    cap_seed hs (0,2,4) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,2,3) true (183862098073/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 0 2 3 true
              [(-1,[0, 1]), (1,[0, 2])] ((183862098073/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (13047290001/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-13047290001/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (739975193/1562500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-739975193/1562500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (51072963537/220000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-51072963537/220000000000))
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
    cost_seed p.domain hs (2,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,3,6,8,9⟩
def clause : Clause := [[(-1,[36, 89]), (1,[38, 69]), (-1,[39, 68])]]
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
def rel : Relation := Relation.plucker ⟨3,0,4,8,9⟩
def clause : Clause := [[(1,[34, 389]), (-1,[38, 349]), (-1,[39, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,0,5,7,9⟩
def clause : Clause := [[(-1,[35, 379]), (-1,[37, 359]), (1,[39, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,0,3,4,9⟩
def clause : Clause := [[(-1,[35, 459]), (1,[45, 359]), (-1,[59, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,2,4,1,9⟩
def clause : Clause := [[(-1,[245, 159]), (-1,[125, 459]), (1,[259, 145])]]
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
def rel : Relation := Relation.plucker ⟨9,0,3,5,1⟩
def clause : Clause := [[(-1,[39, 159]), (1,[59, 139]), (-1,[19, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨9,0,3,1,8⟩
def clause : Clause := [[(-1,[39, 189]), (-1,[19, 389]), (1,[89, 139])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 3 2 4 1 8
def clause : Clause := [[(-1,[124, 38]), (-1,[148, 23]), (1,[128, 34]), (-1,[248, 13])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 3 2 5 6 9
def clause : Clause := [[(1,[256, 39]), (-1,[569, 23]), (-1,[269, 35]), (-1,[259, 36])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 3 2 6 8 9
def clause : Clause := [[(1,[268, 39]), (-1,[689, 23]), (-1,[289, 36]), (-1,[269, 38])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 4 2 3 5 7
def clause : Clause := [[(-1,[235, 47]), (-1,[357, 24]), (-1,[257, 34]), (1,[237, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 6 2 4 1 8
def clause : Clause := [[(-1,[124, 68]), (-1,[148, 26]), (1,[128, 46]), (-1,[248, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 0 8 2 1 6 9
def clause : Clause := [[(-1,[126, 89]), (1,[169, 28]), (-1,[269, 18]), (-1,[129, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 0 9 2 3 5 7
def clause : Clause := [[(1,[235, 79]), (-1,[357, 29]), (-1,[257, 39]), (-1,[237, 59])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 0 9 3 1 7 8
def clause : Clause := [[(1,[137, 89]), (-1,[178, 39]), (-1,[378, 19]), (-1,[138, 79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 2 5 0 3 7 9
def clause : Clause := [[(-1,[37, 259]), (-1,[379, 25]), (1,[79, 235]), (-1,[39, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 2 5 0 4 1 7
def clause : Clause := [[(-1,[14, 257]), (-1,[147, 25]), (1,[17, 245]), (-1,[47, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 2 5 3 1 7 9
def clause : Clause := [[(-1,[137, 259]), (1,[179, 235]), (-1,[379, 125]), (-1,[139, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 2 5 4 1 6 7
def clause : Clause := [[(-1,[146, 257]), (1,[167, 245]), (-1,[467, 125]), (-1,[147, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 2 6 0 3 5 9
def clause : Clause := [[(-1,[35, 269]), (-1,[359, 26]), (-1,[59, 236]), (1,[39, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 2 7 0 3 5 9
def clause : Clause := [[(1,[35, 279]), (-1,[359, 27]), (-1,[59, 237]), (-1,[39, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 2 9 0 3 6 7
def clause : Clause := [[(-1,[36, 279]), (1,[367, 29]), (-1,[67, 239]), (-1,[37, 269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 2 9 0 3 6 8
def clause : Clause := [[(-1,[36, 289]), (1,[368, 29]), (-1,[68, 239]), (-1,[38, 269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 3 6 2 4 1 8
def clause : Clause := [[(-1,[124, 368]), (-1,[148, 236]), (1,[128, 346]), (-1,[248, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 3 9 0 2 4 7
def clause : Clause := [[(-1,[24, 379]), (1,[247, 39]), (-1,[47, 239]), (-1,[27, 349])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 3 9 0 2 5 7
def clause : Clause := [[(-1,[25, 379]), (-1,[257, 39]), (1,[57, 239]), (-1,[27, 359])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 3 9 0 4 5 7
def clause : Clause := [[(-1,[45, 379]), (1,[457, 39]), (-1,[57, 349]), (-1,[47, 359])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 3 9 2 5 1 7
def clause : Clause := [[(-1,[125, 379]), (1,[157, 239]), (-1,[127, 359]), (-1,[257, 139])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 3 9 2 1 7 8
def clause : Clause := [[(-1,[127, 389]), (-1,[178, 239]), (1,[278, 139]), (-1,[128, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 1 7 0 3 5 8
def clause : Clause := [[(-1,[35, 178]), (-1,[358, 17]), (1,[58, 137]), (-1,[38, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 6 7 0 3 5 9
def clause : Clause := [[(1,[35, 679]), (-1,[359, 67]), (-1,[59, 367]), (-1,[39, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 6 8 0 3 5 1
def clause : Clause := [[(1,[35, 168]), (-1,[135, 68]), (-1,[15, 368]), (-1,[13, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 7 8 0 3 1 9
def clause : Clause := [[(-1,[13, 789]), (1,[139, 78]), (-1,[19, 378]), (-1,[39, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (0,3,7,9)
def clause : Clause := [[(-1,[37]), (-1,[79]), (1,[39]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (2,3,7,9)
def clause : Clause := [[(-1,[237]), (-1,[279]), (1,[239]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [[(-1,[257]), (-1,[278]), (1,[258]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (2,1,6,9)
def clause : Clause := [[(-1,[126]), (-1,[269]), (1,[129]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (2,7,8,9)
def clause : Clause := [[(-1,[278]), (1,[289]), (-1,[279]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (3,6,7,9)
def clause : Clause := [[(-1,[367]), (-1,[379]), (1,[369]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (4,5,6,7)
def clause : Clause := [[(1,[456]), (-1,[467]), (-1,[457]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.supportPent (3,8,4,7,0) true
def clause : Clause := [(rel.index facts true).getD []]
end C64

namespace C65
def rel : Relation := Relation.supportPent (8,4,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C65

namespace C66
def terms : SignedPoly := earSupportTerms (2,4,5,9,1) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C66

namespace C67
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,5,0)]), (-1,[(5,6,7)]), (-1,[(0,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C67

namespace C68
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,9,0)]), (-1,[(9,6,7)]), (-1,[(0,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C68

namespace C69
def terms : SignedPoly := [((-10137/20000),[]), (1,[(1,2,4)]), (1,[(2,6,7)]), (1,[(4,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C69

namespace C70
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [[(1,[25]), (-1,[26]), (-1,[256]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [[(1,[27]), (-1,[26]), (-1,[267]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (0,2,9) 6
def clause : Clause := [[(1,[29]), (-1,[26]), (-1,[269]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (0,3,9) 7
def clause : Clause := [[(1,[39]), (-1,[37]), (-1,[379]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.fan (0,8,9) 7
def clause : Clause := [[(1,[89]), (-1,[78]), (-1,[789]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.fan (2,3,9) 7
def clause : Clause := [[(1,[239]), (-1,[237]), (-1,[379]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.fan (2,5,8) 7
def clause : Clause := [[(1,[258]), (-1,[257]), (-1,[578]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.fan (3,5,6) 7
def clause : Clause := [[(1,[356]), (-1,[357]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.fan (3,6,9) 7
def clause : Clause := [[(1,[369]), (-1,[367]), (-1,[679]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [[(1,[456]), (-1,[457]), (-1,[567]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.fan (5,6,8) 7
def clause : Clause := [[(1,[568]), (-1,[567]), (-1,[678]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨0,3,1,8,9⟩
def clause : Clause := [[(-1,[13, 89]), (-1,[38, 19]), (1,[39, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.plucker ⟨0,3,6,7,9⟩
def clause : Clause := [[(-1,[36, 79]), (1,[37, 69]), (-1,[39, 67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.plucker ⟨3,0,4,7,9⟩
def clause : Clause := [[(-1,[34, 379]), (-1,[37, 349]), (1,[39, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.plucker ⟨4,2,5,1,9⟩
def clause : Clause := [[(-1,[245, 149]), (-1,[124, 459]), (1,[249, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.plucker ⟨4,2,1,6,7⟩
def clause : Clause := [[(-1,[124, 467]), (-1,[246, 147]), (1,[247, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.plucker ⟨5,0,3,4,8⟩
def clause : Clause := [[(-1,[35, 458]), (-1,[45, 358]), (1,[58, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.plucker ⟨6,2,3,1,9⟩
def clause : Clause := [[(1,[236, 169]), (-1,[126, 369]), (-1,[269, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.plucker ⟨7,0,2,3,9⟩
def clause : Clause := [[(-1,[27, 379]), (-1,[37, 279]), (1,[79, 237])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.plucker ⟨7,0,3,5,9⟩
def clause : Clause := [[(-1,[37, 579]), (-1,[57, 379]), (1,[79, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.plucker ⟨9,0,2,3,7⟩
def clause : Clause := [[(-1,[29, 379]), (-1,[39, 279]), (1,[79, 239])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.six 0 3 2 4 5 9
def clause : Clause := [[(-1,[245, 39]), (-1,[459, 23]), (-1,[259, 34]), (1,[249, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.six 0 3 2 5 7 9
def clause : Clause := [[(-1,[257, 39]), (-1,[579, 23]), (1,[279, 35]), (-1,[259, 37])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.six 0 3 2 5 8 9
def clause : Clause := [[(-1,[258, 39]), (-1,[589, 23]), (1,[289, 35]), (-1,[259, 38])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.six 0 6 3 1 8 9
def clause : Clause := [[(1,[138, 69]), (-1,[189, 36]), (-1,[389, 16]), (-1,[139, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.six 0 7 3 4 1 8
def clause : Clause := [[(1,[134, 78]), (-1,[148, 37]), (-1,[138, 47]), (-1,[348, 17])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.six 2 6 0 3 7 8
def clause : Clause := [[(1,[37, 268]), (-1,[378, 26]), (-1,[78, 236]), (-1,[38, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.six 2 7 4 5 1 9
def clause : Clause := [[(1,[145, 279]), (-1,[159, 247]), (-1,[149, 257]), (-1,[459, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.six 2 9 0 3 4 6
def clause : Clause := [[(-1,[34, 269]), (1,[346, 29]), (-1,[46, 239]), (-1,[36, 249])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.six 3 7 4 5 1 9
def clause : Clause := [[(-1,[145, 379]), (-1,[159, 347]), (1,[149, 357]), (-1,[459, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.six 4 7 0 3 5 8
def clause : Clause := [[(-1,[35, 478]), (-1,[358, 47]), (1,[58, 347]), (-1,[38, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.six 5 6 3 4 7 9
def clause : Clause := [[(-1,[347, 569]), (1,[479, 356]), (-1,[379, 456]), (-1,[349, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.six 5 6 3 7 8 9
def clause : Clause := [[(-1,[378, 569]), (1,[789, 356]), (-1,[389, 567]), (-1,[379, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.six 1 7 0 3 4 8
def clause : Clause := [[(-1,[34, 178]), (-1,[348, 17]), (1,[48, 137]), (-1,[38, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.six 1 7 0 3 8 9
def clause : Clause := [[(-1,[38, 179]), (-1,[389, 17]), (1,[89, 137]), (-1,[39, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.six 1 7 2 3 4 8
def clause : Clause := [[(-1,[234, 178]), (-1,[348, 127]), (1,[248, 137]), (-1,[238, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.six 7 9 0 3 5 8
def clause : Clause := [[(1,[35, 789]), (-1,[358, 79]), (-1,[58, 379]), (-1,[38, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.affine (0,2,6,9)
def clause : Clause := [[(-1,[26]), (-1,[69]), (1,[29]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.supportPent (9,6,2,7,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C123

namespace C124
def rel : Relation := Relation.supportPent (5,4,8,3,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C124

namespace C125
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C125

namespace C126
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C126

namespace C127
def rel : Relation := Relation.fan (2,8,9) 7
def clause : Clause := [[(1,[289]), (-1,[278]), (-1,[789]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.plucker ⟨0,3,5,6,7⟩
def clause : Clause := [[(-1,[35, 67]), (-1,[36, 57]), (1,[37, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.plucker ⟨0,3,1,6,7⟩
def clause : Clause := [[(-1,[13, 67]), (-1,[36, 17]), (1,[37, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.plucker ⟨2,3,1,6,9⟩
def clause : Clause := [[(-1,[123, 269]), (1,[236, 129]), (-1,[239, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C132

namespace C133
def rel : Relation := Relation.plucker ⟨9,3,4,5,1⟩
def clause : Clause := [[(-1,[349, 159]), (1,[359, 149]), (-1,[139, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C133

namespace C134
def rel : Relation := Relation.plucker ⟨9,4,5,1,6⟩
def clause : Clause := [[(-1,[459, 169]), (1,[149, 569]), (-1,[469, 159])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C134

namespace C135
def rel : Relation := Relation.six 0 7 3 4 5 8
def clause : Clause := [[(1,[345, 78]), (-1,[458, 37]), (-1,[358, 47]), (-1,[348, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C135

namespace C136
def rel : Relation := Relation.six 3 5 0 2 4 7
def clause : Clause := [[(-1,[24, 357]), (1,[247, 35]), (-1,[47, 235]), (-1,[27, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C136

namespace C137
def rel : Relation := Relation.six 3 9 0 5 6 7
def clause : Clause := [[(-1,[56, 379]), (-1,[567, 39]), (-1,[67, 359]), (1,[57, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C137

namespace C138
def rel : Relation := Relation.six 5 7 2 3 1 9
def clause : Clause := [[(-1,[123, 579]), (-1,[139, 257]), (-1,[129, 357]), (1,[239, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C138

namespace C139
def rel : Relation := Relation.affine (0,3,4,7)
def clause : Clause := [[(-1,[34]), (-1,[47]), (1,[37]), (1,[347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C139

namespace C140
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C140

namespace C141
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C141

namespace C142
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C142

namespace C143
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C143

namespace C144
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(1,[356]), (-1,[367]), (-1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C144

namespace C145
def rel : Relation := Relation.supportPent (3,8,4,5,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C145

namespace C146
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C146

namespace C147
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C147

namespace C148
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C148

namespace C149
def rel : Relation := Relation.plucker ⟨7,0,2,5,9⟩
def clause : Clause := [[(-1,[27, 579]), (1,[57, 279]), (-1,[79, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C149

namespace C150
def rel : Relation := Relation.plucker ⟨7,0,3,5,6⟩
def clause : Clause := [[(-1,[37, 567]), (1,[57, 367]), (-1,[67, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C150

namespace C151
def rel : Relation := Relation.plucker ⟨7,0,3,1,8⟩
def clause : Clause := [[(-1,[37, 178]), (-1,[17, 378]), (1,[78, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C151

namespace C152
def rel : Relation := Relation.plucker ⟨7,0,3,8,9⟩
def clause : Clause := [[(1,[37, 789]), (-1,[78, 379]), (-1,[79, 378])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C152

namespace C153
def rel : Relation := Relation.plucker ⟨7,2,5,1,9⟩
def clause : Clause := [[(-1,[257, 179]), (-1,[127, 579]), (1,[279, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C153

namespace C154
def rel : Relation := Relation.plucker ⟨7,3,5,6,8⟩
def clause : Clause := [[(-1,[357, 678]), (1,[367, 578]), (-1,[378, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C154

namespace C155
def rel : Relation := Relation.plucker ⟨9,0,2,5,7⟩
def clause : Clause := [[(-1,[29, 579]), (-1,[59, 279]), (1,[79, 259])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C155

namespace C156
def rel : Relation := Relation.six 0 3 5 1 7 8
def clause : Clause := [[(-1,[157, 38]), (-1,[178, 35]), (-1,[578, 13]), (1,[158, 37])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C156

namespace C157
def rel : Relation := Relation.six 0 6 3 5 1 8
def clause : Clause := [[(-1,[135, 68]), (-1,[158, 36]), (1,[138, 56]), (-1,[358, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C157

namespace C158
def rel : Relation := Relation.six 0 8 3 5 6 7
def clause : Clause := [[(-1,[356, 78]), (-1,[567, 38]), (1,[367, 58]), (-1,[357, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C158

namespace C159
def rel : Relation := Relation.six 2 5 3 1 7 8
def clause : Clause := [[(1,[137, 258]), (-1,[178, 235]), (-1,[378, 125]), (-1,[138, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C159

namespace C160
def rel : Relation := Relation.six 5 6 0 3 7 9
def clause : Clause := [[(-1,[37, 569]), (-1,[379, 56]), (1,[79, 356]), (-1,[39, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C160

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause, C137.clause, C138.clause, C139.clause, C140.clause, C141.clause, C142.clause, C143.clause, C144.clause, C145.clause, C146.clause, C147.clause, C148.clause, C149.clause, C150.clause, C151.clause, C152.clause, C153.clause, C154.clause, C155.clause, C156.clause, C157.clause, C158.clause, C159.clause, C160.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,8,4,7,0) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,4,5,9,1) true (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 2 4 5 9 1 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,4,5) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,9) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C67.terms (by
      have hS := p.triangle_spread (i := 2) (j := 5) (k := 0) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 5) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 5) (c := 0) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 5)|+|sarea (W 6) (W 7) (W 0)| ≤ sarea (W 3) (W 5) (W 0) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 5) := Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 0) := Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C67.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 5) (W 6) (W 7),sarea_cycle (W 0) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C68.terms (by
      have hS := p.triangle_spread (i := 2) (j := 6) (k := 0) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 9) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 9) (c := 0) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 0)| ≤ sarea (W 3) (W 9) (W 0) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 0) := Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C68.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 0) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C69.terms (by
      have hS := p.triangle_spread (i := 7) (j := 1) (k := 4) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 1) (b := 2) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 2) (c := 4) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 2)|+|sarea (W 6) (W 7) (W 4)| ≤ sarea (W 1) (W 2) (W 4) at hS
      have hb : sarea (W 6) (W 7) (W 2) < 0 := Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C69.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 2) (W 6) (W 7),sarea_cycle (W 4) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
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
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel false (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel false (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel false (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel false (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel false (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel false (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel false (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel true (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel false (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel false (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (9,6,2,7,5) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,4,8,3,6) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C125.terms (by
      have h := p.upper_area.1
      norm_num [C125.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C126.terms (by
      have h := p.upper_area.2
      norm_num [C126.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel true (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel false (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel false (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel false (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel true (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel true (by decide) (by decide +kernel)),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel true (by decide) (by decide +kernel)),
    (by rw [← C134.index_eq]; exact equation_clause hs C134.rel false (by decide) (by decide +kernel)),
    (by rw [← C135.index_eq]; exact equation_clause hs C135.rel false (by decide) (by decide +kernel)),
    (by rw [← C136.index_eq]; exact equation_clause hs C136.rel false (by decide) (by decide +kernel)),
    (by rw [← C137.index_eq]; exact equation_clause hs C137.rel true (by decide) (by decide +kernel)),
    (by rw [← C138.index_eq]; exact equation_clause hs C138.rel true (by decide) (by decide +kernel)),
    (by rw [← C139.index_eq]; exact equation_clause hs C139.rel false (by decide) (by decide +kernel)),
    (by rw [← C140.index_eq]; exact equation_clause hs C140.rel true (by decide) (by decide +kernel)),
    (by rw [← C141.index_eq]; exact equation_clause hs C141.rel true (by decide) (by decide +kernel)),
    (by rw [← C142.index_eq]; exact equation_clause hs C142.rel false (by decide) (by decide +kernel)),
    (by rw [← C143.index_eq]; exact equation_clause hs C143.rel true (by decide) (by decide +kernel)),
    (by rw [← C144.index_eq]; exact equation_clause hs C144.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,8,4,5,7) true (by decide +kernel) (by decide +kernel),
    (by rw [← C146.index_eq]; exact equation_clause hs C146.rel true (by decide) (by decide +kernel)),
    (by rw [← C147.index_eq]; exact equation_clause hs C147.rel true (by decide) (by decide +kernel)),
    (by rw [← C148.index_eq]; exact equation_clause hs C148.rel true (by decide) (by decide +kernel)),
    (by rw [← C149.index_eq]; exact equation_clause hs C149.rel false (by decide) (by decide +kernel)),
    (by rw [← C150.index_eq]; exact equation_clause hs C150.rel false (by decide) (by decide +kernel)),
    (by rw [← C151.index_eq]; exact equation_clause hs C151.rel false (by decide) (by decide +kernel)),
    (by rw [← C152.index_eq]; exact equation_clause hs C152.rel true (by decide) (by decide +kernel)),
    (by rw [← C153.index_eq]; exact equation_clause hs C153.rel false (by decide) (by decide +kernel)),
    (by rw [← C154.index_eq]; exact equation_clause hs C154.rel false (by decide) (by decide +kernel)),
    (by rw [← C155.index_eq]; exact equation_clause hs C155.rel true (by decide) (by decide +kernel)),
    (by rw [← C156.index_eq]; exact equation_clause hs C156.rel false (by decide) (by decide +kernel)),
    (by rw [← C157.index_eq]; exact equation_clause hs C157.rel false (by decide) (by decide +kernel)),
    (by rw [← C158.index_eq]; exact equation_clause hs C158.rel false (by decide) (by decide +kernel)),
    (by rw [← C159.index_eq]; exact equation_clause hs C159.rel true (by decide) (by decide +kernel)),
    (by rw [← C160.index_eq]; exact equation_clause hs C160.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [8, 64, 60], ⟨169, false, (385981/1000000)⟩⟩, ⟨.polynomial 1, [91, 80, 90, 82, 21], ⟨15, true, (27377/250000)⟩⟩, ⟨.polynomial 2, [90, 78, 87, 79, 23], ⟨69, true, (158169/1000000)⟩⟩, ⟨.polynomial 3, [77, 71, 75, 72, 12], ⟨234, true, (111243/1000000)⟩⟩, ⟨.polynomial 4, [73, 64, 71, 68, 12], ⟨246, true, (158203/1000000)⟩⟩, ⟨.polynomial 5, [95, 61, 91, 63, 29], ⟨358, true, (24679/200000)⟩⟩, ⟨.polynomial 6, [95, 62, 92, 63, 30], ⟨138, true, (96113/500000)⟩⟩, ⟨.polynomial 7, [93, 62, 92, 63, 31], ⟨389, true, (3137/20000)⟩⟩]
def state0 : List Endpoint := [⟨389, true, (3137/20000)⟩, ⟨138, true, (96113/500000)⟩, ⟨358, true, (24679/200000)⟩, ⟨246, true, (158203/1000000)⟩, ⟨234, true, (111243/1000000)⟩, ⟨69, true, (158169/1000000)⟩, ⟨15, true, (27377/250000)⟩, ⟨169, false, (385981/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [98, 57, 95, 61, 28], ⟨357, true, (27377/250000)⟩⟩, ⟨.polynomial 9, [5, 52, 78, 65, 15], ⟨248, true, (4399/40000)⟩⟩, ⟨.polynomial 10, [100, 56, 91, 68, 29], ⟨359, true, (6969/62500)⟩⟩, ⟨.polynomial 11, [81, 50, 77, 57, 13], ⟨259, true, (441/4000)⟩⟩, ⟨.polynomial 12, [101, 55, 95, 5, 18], ⟨18, true, (6051/40000)⟩⟩, ⟨.polynomial 13, [82, 52, 75, 61, 24], ⟨149, true, (122233/1000000)⟩⟩, ⟨.polynomial 14, [100, 57, 1, 70, 18], ⟨48, true, (66601/500000)⟩⟩, ⟨.polynomial 15, [100, 54, 94, 4, 18], ⟨59, true, (108567/1000000)⟩⟩]
def state1 : List Endpoint := [⟨59, true, (108567/1000000)⟩, ⟨48, true, (66601/500000)⟩, ⟨149, true, (122233/1000000)⟩, ⟨18, true, (6051/40000)⟩, ⟨259, true, (441/4000)⟩, ⟨359, true, (6969/62500)⟩, ⟨248, true, (4399/40000)⟩, ⟨357, true, (27377/250000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [101, 47, 95, 8, 19], ⟨89, true, (150879/500000)⟩⟩, ⟨.polynomial 17, [86, 103, 60, 114, 7, 106, 41], ⟨128, true, (4743/15625)⟩⟩, ⟨.polynomial 18, [54, 115, 78, 108, 6, 106, 38], ⟨256, true, (50491/500000)⟩⟩, ⟨.polynomial 19, [49, 116, 78, 107, 79, 105, 39], ⟨268, true, (94201/1000000)⟩⟩, ⟨.polynomial 20, [95, 102, 11, 116, 85, 111, 39], ⟨237, true, (249/2000)⟩⟩, ⟨.polynomial 21, [90, 98, 64, 115, 11, 101, 30], ⟨46, true, (123817/1000000)⟩⟩, ⟨.polynomial 22, [86, 5, 82, 9, 84, 99, 48], ⟨169, true, (60379/500000)⟩⟩, ⟨.polynomial 23, [14, 115, 88, 108, 2, 7, 39], ⟨79, true, (162291/1000000)⟩⟩]
def state2 : List Endpoint := [⟨79, true, (162291/1000000)⟩, ⟨169, true, (60379/500000)⟩, ⟨46, true, (123817/1000000)⟩, ⟨237, true, (249/2000)⟩, ⟨268, true, (94201/1000000)⟩, ⟨256, true, (50491/500000)⟩, ⟨128, true, (4743/15625)⟩, ⟨89, true, (150879/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [56, 109, 74, 103, 17, 0, 41], ⟨137, true, (60907/500000)⟩⟩, ⟨.polynomial 25, [112, 13, 74, 120, 110, 90, 41], ⟨79, true, (90587/500000)⟩⟩, ⟨.polynomial 26, [109, 91, 70, 121, 108, 92, 40], ⟨17, true, (61683/500000)⟩⟩, ⟨.polynomial 27, [2, 15, 76, 93, 78, 92, 43], ⟨179, true, (53277/500000)⟩⟩, ⟨.polynomial 28, [73, 93, 70, 94, 72, 9, 42], ⟨167, true, (49501/500000)⟩⟩, ⟨.polynomial 29, [119, 89, 18, 123, 13, 102, 49], ⟨256, true, (25719/250000)⟩⟩, ⟨.polynomial 30, [19, 123, 14, 9, 115, 95, 53], ⟨279, true, (125957/1000000)⟩⟩, ⟨.polynomial 31, [119, 0, 109, 102, 118, 91, 56], ⟨367, true, (56499/500000)⟩⟩]
def state3 : List Endpoint := [⟨367, true, (56499/500000)⟩, ⟨279, true, (125957/1000000)⟩, ⟨256, true, (25719/250000)⟩, ⟨167, true, (49501/500000)⟩, ⟨179, true, (53277/500000)⟩, ⟨17, true, (61683/500000)⟩, ⟨79, true, (90587/500000)⟩, ⟨137, true, (60907/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [120, 91, 109, 103, 118, 92, 57], ⟨368, true, (138283/1000000)⟩⟩, ⟨.polynomial 33, [102, 0, 76, 106, 23, 85, 42], ⟨346, true, (162451/1000000)⟩⟩, ⟨.polynomial 34, [130, 83, 116, 105, 127, 89, 54], ⟨247, true, (2206/15625)⟩⟩, ⟨.polynomial 35, [130, 84, 100, 120, 128, 24, 50], ⟨57, true, (181697/1000000)⟩⟩, ⟨.polynomial 36, [120, 85, 0, 91, 118, 25, 56], ⟨457, true, (23749/250000)⟩⟩, ⟨.polynomial 37, [103, 86, 100, 26, 102, 88, 52], ⟨157, true, (132971/1000000)⟩⟩, ⟨.polynomial 38, [101, 30, 70, 109, 20, 87, 41], ⟨278, true, (141939/1000000)⟩⟩, ⟨.polynomial 39, [129, 71, 33, 12, 125, 1, 57], ⟨137, true, (34493/250000)⟩⟩]
def state4 : List Endpoint := [⟨137, true, (34493/250000)⟩, ⟨278, true, (141939/1000000)⟩, ⟨157, true, (132971/1000000)⟩, ⟨457, true, (23749/250000)⟩, ⟨57, true, (181697/1000000)⟩, ⟨247, true, (2206/15625)⟩, ⟨346, true, (162451/1000000)⟩, ⟨368, true, (138283/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨137, true, (34493/250000)⟩, ⟨278, true, (141939/1000000)⟩, ⟨157, true, (132971/1000000)⟩, ⟨457, true, (23749/250000)⟩, ⟨57, true, (181697/1000000)⟩, ⟨247, true, (2206/15625)⟩, ⟨346, true, (162451/1000000)⟩, ⟨368, true, (138283/1000000)⟩, ⟨367, true, (56499/500000)⟩, ⟨279, true, (125957/1000000)⟩, ⟨256, true, (25719/250000)⟩, ⟨167, true, (49501/500000)⟩, ⟨179, true, (53277/500000)⟩, ⟨17, true, (61683/500000)⟩, ⟨79, true, (90587/500000)⟩, ⟨169, true, (60379/500000)⟩, ⟨46, true, (123817/1000000)⟩, ⟨237, true, (249/2000)⟩, ⟨268, true, (94201/1000000)⟩, ⟨59, true, (108567/1000000)⟩, ⟨48, true, (66601/500000)⟩, ⟨149, true, (122233/1000000)⟩, ⟨259, true, (441/4000)⟩, ⟨359, true, (6969/62500)⟩, ⟨248, true, (4399/40000)⟩, ⟨357, true, (27377/250000)⟩, ⟨389, true, (3137/20000)⟩, ⟨358, true, (24679/200000)⟩, ⟨246, true, (158203/1000000)⟩, ⟨234, true, (111243/1000000)⟩, ⟨69, true, (158169/1000000)⟩, ⟨15, true, (27377/250000)⟩, ⟨169, false, (385981/1000000)⟩, ⟨189, false, (36802063869/55000000000)⟩, ⟨149, false, (219961273/440000000)⟩, ⟨145, false, (419988319/800000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (1724531037/3437500000)⟩, ⟨134, false, (86908937327/100000000000)⟩, ⟨345, false, (821840859/1562500000)⟩, ⟨129, false, (629178210873/1100000000000)⟩, ⟨128, false, (5083934969/6250000000)⟩, ⟨258, false, (378763439841/500000000000)⟩, ⟨125, false, (20645771637/25000000000)⟩, ⟨249, false, (10649824243/12500000000)⟩, ⟨124, false, (5443245371/6250000000)⟩, ⟨245, false, (67949375909/100000000000)⟩, ⟨239, false, (334619/500000)⟩, ⟨235, false, (334619/500000)⟩, ⟨89, false, (3347419181/3906250000)⟩, ⟨58, false, (52937752401/62500000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (181790472973/220000000000)⟩, ⟨38, false, (629311071473/1100000000000)⟩, ⟨13, false, (3177445531/5000000000)⟩, ⟨35, false, (86671/100000)⟩, ⟨34, false, (82442468053/100000000000)⟩, ⟨29, false, (3096001193301/5500000000000)⟩, ⟨28, false, (3100700139201/5500000000000)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (183862098073/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨568, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (739975193/1562500000)⟩, ⟨349, true, (51072963537/220000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (380011681/800000000)⟩, ⟨345, true, (13329/100000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 24, 25, 26, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 89, 90, 92, 94, 95, 96, 97, 98, 100, 101, 104, 105, 109, 112, 114, 117, 118, 119, 120, 122, 125, 128, 129, 130, 134, 137] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [23, 92, 19, 8, 96, 67, 55], ⟨679, true, (50293/500000)⟩⟩, ⟨.polynomial 41, [80, 92, 32, 8, 99, 67, 56], ⟨168, true, (1581/10000)⟩⟩, ⟨.polynomial 42, [100, 63, 95, 79, 98, 64, 38], ⟨78, true, (71839/500000)⟩⟩, ⟨.polynomial 43, [103, 94, 21], ⟨28, true, (280201/1000000)⟩⟩, ⟨.polynomial 44, [101, 20, 10], ⟨34, true, (94817/250000)⟩⟩, ⟨.polynomial 45, [102, 97, 13], ⟨37, true, (149499/500000)⟩⟩, ⟨.polynomial 46, [103, 97, 13], ⟨38, true, (324283/1000000)⟩⟩, ⟨.polynomial 47, [59, 21, 83], ⟨37, false, (552147/1000000)⟩⟩]
def state5 : List Endpoint := [⟨37, false, (552147/1000000)⟩, ⟨38, true, (324283/1000000)⟩, ⟨37, true, (149499/500000)⟩, ⟨34, true, (94817/250000)⟩, ⟨28, true, (280201/1000000)⟩, ⟨78, true, (71839/500000)⟩, ⟨168, true, (1581/10000)⟩, ⟨679, true, (50293/500000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [103, 12, 11], ⟨45, true, (369693/1000000)⟩⟩, ⟨.polynomial 49, [104, 22, 82], ⟨14, true, (154683/500000)⟩⟩, ⟨.polynomial 50, [14, 7, 75], ⟨58, true, (3347/8000)⟩⟩, ⟨.polynomial 51, [8, 25, 72], ⟨89, true, (104463/250000)⟩⟩, ⟨.polynomial 52, [29, 21, 88], ⟨239, true, (343457/1000000)⟩⟩, ⟨.polynomial 53, [18, 22, 82], ⟨249, true, (360141/1000000)⟩⟩, ⟨.polynomial 54, [101, 15, 79], ⟨258, true, (327939/1000000)⟩⟩, ⟨.polynomial 55, [101, 100, 26], ⟨127, true, (142501/500000)⟩⟩]
def state6 : List Endpoint := [⟨127, true, (142501/500000)⟩, ⟨258, true, (327939/1000000)⟩, ⟨249, true, (360141/1000000)⟩, ⟨239, true, (343457/1000000)⟩, ⟨89, true, (104463/250000)⟩, ⟨58, true, (3347/8000)⟩, ⟨14, true, (154683/500000)⟩, ⟨45, true, (369693/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 56, [102, 34, 14], ⟨128, true, (345301/1000000)⟩⟩, ⟨.polynomial 57, [103, 101, 32], ⟨129, true, (153379/500000)⟩⟩, ⟨.polynomial 58, [19, 27, 79], ⟨289, true, (5639/15625)⟩⟩, ⟨.polynomial 59, [19, 95, 31], ⟨139, true, (168763/500000)⟩⟩, ⟨.polynomial 60, [28, 96, 19], ⟨369, true, (38323/125000)⟩⟩, ⟨.polynomial 61, [24, 92, 88], ⟨456, true, (70249/250000)⟩⟩, ⟨.polynomial 62, [24, 87, 84], ⟨158, true, (318971/1000000)⟩⟩, ⟨.polynomial 63, [85, 35, 84], ⟨189, true, (146277/500000)⟩⟩]
def state7 : List Endpoint := [⟨189, true, (146277/500000)⟩, ⟨158, true, (318971/1000000)⟩, ⟨456, true, (70249/250000)⟩, ⟨369, true, (38323/125000)⟩, ⟨139, true, (168763/500000)⟩, ⟨289, true, (5639/15625)⟩, ⟨129, true, (153379/500000)⟩, ⟨128, true, (345301/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 64, [17, 16], ⟨378, true, (18657/125000)⟩⟩, ⟨.polynomial 65, [97, 58], ⟨489, true, (9651/100000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [85, 54, 42, 126, 19, 115, 107], ⟨368, true, (36507/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [85, 45, 118, 127, 17, 115, 99], ⟨146, true, (352533/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [86, 46, 119, 128, 123, 33, 98], ⟨467, true, (25237/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [87, 47, 120, 129, 42, 13, 91], ⟨167, true, (129747/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [87, 114, 60, 130, 34, 117, 94], ⟨567, true, (107653/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [86, 56, 35, 25, 127, 50], ⟨79, true, (182943/1000000)⟩⟩]
def state8 : List Endpoint := [⟨79, true, (182943/1000000)⟩, ⟨567, true, (107653/1000000)⟩, ⟨167, true, (129747/1000000)⟩, ⟨467, true, (25237/250000)⟩, ⟨146, true, (352533/1000000)⟩, ⟨368, true, (36507/250000)⟩, ⟨489, true, (9651/100000)⟩, ⟨378, true, (18657/125000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [86, 110, 126, 129, 52, 113, 104], ⟨468, true, (126103/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [86, 6, 124, 130, 132, 22], ⟨56, true, (90413/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,9, true⟩, [87, 7, 125, 131, 130, 22], ⟨69, true, (180741/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,4, true⟩, [88, 8, 126, 132, 91, 116], ⟨346, false, (67659/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [89, 9, 127, 133, 91, 63], ⟨356, false, (564869/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,9, true⟩, [90, 10, 128, 134, 89, 63], ⟨369, false, (133043/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [91, 11, 129, 135, 69, 117, 15], ⟨156, true, (202741/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,8, false⟩, [92, 12, 130, 136, 89, 76], ⟨568, false, (326591/500000)⟩⟩]
def state9 : List Endpoint := [⟨568, false, (326591/500000)⟩, ⟨156, true, (202741/1000000)⟩, ⟨369, false, (133043/250000)⟩, ⟨356, false, (564869/1000000)⟩, ⟨346, false, (67659/125000)⟩, ⟨69, true, (180741/1000000)⟩, ⟨56, true, (90413/500000)⟩, ⟨468, true, (126103/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨568, false, (326591/500000)⟩, ⟨156, true, (202741/1000000)⟩, ⟨369, false, (133043/250000)⟩, ⟨356, false, (564869/1000000)⟩, ⟨346, false, (67659/125000)⟩, ⟨69, true, (180741/1000000)⟩, ⟨56, true, (90413/500000)⟩, ⟨468, true, (126103/1000000)⟩, ⟨79, true, (182943/1000000)⟩, ⟨567, true, (107653/1000000)⟩, ⟨167, true, (129747/1000000)⟩, ⟨467, true, (25237/250000)⟩, ⟨146, true, (352533/1000000)⟩, ⟨368, true, (36507/250000)⟩, ⟨489, true, (9651/100000)⟩, ⟨378, true, (18657/125000)⟩, ⟨189, true, (146277/500000)⟩, ⟨456, true, (70249/250000)⟩, ⟨369, true, (38323/125000)⟩, ⟨139, true, (168763/500000)⟩, ⟨289, true, (5639/15625)⟩, ⟨129, true, (153379/500000)⟩, ⟨128, true, (345301/1000000)⟩, ⟨258, true, (327939/1000000)⟩, ⟨249, true, (360141/1000000)⟩, ⟨239, true, (343457/1000000)⟩, ⟨58, true, (3347/8000)⟩, ⟨45, true, (369693/1000000)⟩, ⟨38, true, (324283/1000000)⟩, ⟨37, true, (149499/500000)⟩, ⟨34, true, (94817/250000)⟩, ⟨28, true, (280201/1000000)⟩, ⟨78, true, (71839/500000)⟩, ⟨168, true, (1581/10000)⟩, ⟨137, true, (34493/250000)⟩, ⟨57, true, (181697/1000000)⟩, ⟨367, true, (56499/500000)⟩, ⟨279, true, (125957/1000000)⟩, ⟨256, true, (25719/250000)⟩, ⟨46, true, (123817/1000000)⟩, ⟨59, true, (108567/1000000)⟩, ⟨149, true, (122233/1000000)⟩, ⟨259, true, (441/4000)⟩, ⟨359, true, (6969/62500)⟩, ⟨248, true, (4399/40000)⟩, ⟨358, true, (24679/200000)⟩, ⟨246, true, (158203/1000000)⟩, ⟨234, true, (111243/1000000)⟩, ⟨169, false, (385981/1000000)⟩, ⟨189, false, (36802063869/55000000000)⟩, ⟨149, false, (219961273/440000000)⟩, ⟨145, false, (419988319/800000000)⟩, ⟨139, false, (69/100)⟩, ⟨134, false, (86908937327/100000000000)⟩, ⟨345, false, (821840859/1562500000)⟩, ⟨129, false, (629178210873/1100000000000)⟩, ⟨128, false, (5083934969/6250000000)⟩, ⟨258, false, (378763439841/500000000000)⟩, ⟨125, false, (20645771637/25000000000)⟩, ⟨249, false, (10649824243/12500000000)⟩, ⟨124, false, (5443245371/6250000000)⟩, ⟨245, false, (67949375909/100000000000)⟩, ⟨239, false, (334619/500000)⟩, ⟨235, false, (334619/500000)⟩, ⟨89, false, (3347419181/3906250000)⟩, ⟨58, false, (52937752401/62500000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (181790472973/220000000000)⟩, ⟨38, false, (629311071473/1100000000000)⟩, ⟨35, false, (86671/100000)⟩, ⟨34, false, (82442468053/100000000000)⟩, ⟨29, false, (3096001193301/5500000000000)⟩, ⟨28, false, (3100700139201/5500000000000)⟩, ⟨23, false, (183862098073/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨568, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (739975193/1562500000)⟩, ⟨349, true, (51072963537/220000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (380011681/800000000)⟩, ⟨345, true, (13329/100000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 25, 26, 27, 29, 31, 33, 34, 35, 36, 37, 38, 40, 44, 48, 49, 50, 56, 59, 61, 62, 63, 64, 67, 68, 69, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 100, 101, 102, 103, 106, 108, 112, 113, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 133, 134, 135, 136, 137, 138, 139, 140, 141] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 5,9, false⟩, [68, 13, 97, 102, 40, 43, 76], ⟨569, true, (99981/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [69, 14, 98, 103, 99, 20, 17], ⟨169, true, (165189/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 3,4, false⟩, [69, 85, 10, 31, 32, 88], ⟨347, true, (126687/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 3,5, false⟩, [70, 86, 11, 32, 107, 46], ⟨357, true, (59227/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [71, 87, 12, 33, 31, 93, 85], ⟨457, true, (133061/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [72, 88, 13, 34, 31, 50, 81], ⟨578, true, (136349/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,8, false⟩, [72, 1, 41, 106, 37, 50, 29], ⟨278, true, (172179/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [73, 2, 42, 107, 104, 14, 84], ⟨678, true, (63393/500000)⟩⟩]
def state10 : List Endpoint := [⟨678, true, (63393/500000)⟩, ⟨278, true, (172179/1000000)⟩, ⟨578, true, (136349/1000000)⟩, ⟨457, true, (133061/1000000)⟩, ⟨357, true, (59227/500000)⟩, ⟨347, true, (126687/1000000)⟩, ⟨169, true, (165189/1000000)⟩, ⟨569, true, (99981/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [72, 82, 16, 40, 114, 103, 33], ⟨237, true, (8437/62500)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [72, 5, 102, 0, 30, 28, 87], ⟨179, true, (32963/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 6,9, true⟩, [73, 6, 103, 1, 100, 28, 9], ⟨679, true, (15511/125000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 0,2, true⟩, [73, 94, 48, 2, 84, 82], ⟨27, false, (8959/20000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [72, 24, 104, 58, 54, 93, 90], ⟨569, true, (49991/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 0,9, false⟩, [68, 11, 103, 105, 84, 111], ⟨69, false, (182369/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,3, false⟩, [69, 12, 104, 106, 110, 39], ⟨236, true, (101207/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [70, 13, 105, 107, 109, 39], ⟨246, true, (34279/200000)⟩⟩]
def state11 : List Endpoint := [⟨246, true, (34279/200000)⟩, ⟨236, true, (101207/1000000)⟩, ⟨69, false, (182369/500000)⟩, ⟨569, true, (49991/500000)⟩, ⟨27, false, (8959/20000)⟩, ⟨679, true, (15511/125000)⟩, ⟨179, true, (32963/200000)⟩, ⟨237, true, (8437/62500)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 2,8, false⟩, [71, 14, 106, 108, 38, 36], ⟨268, true, (57411/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [72, 15, 107, 109, 64, 105, 103], ⟨346, true, (5939/31250)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [73, 16, 108, 110, 78, 59], ⟨146, false, (113567/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [72, 99, 53, 16, 62, 100, 97], ⟨579, true, (4749/50000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,9, true⟩, [23, 29, 56, 16, 121, 60, 25], ⟨79, true, (117637/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 4,8, true⟩, [73, 11, 104, 55, 108, 100, 35], ⟨478, true, (118771/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 0,1, true⟩, [24, 11, 105, 58, 125, 121, 120], ⟨17, true, (13637/100000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 3,1, false⟩, [25, 12, 106, 59, 107, 75], ⟨137, false, (196139/500000)⟩⟩]
def state12 : List Endpoint := [⟨137, false, (196139/500000)⟩, ⟨17, true, (13637/100000)⟩, ⟨478, true, (118771/1000000)⟩, ⟨79, true, (117637/500000)⟩, ⟨579, true, (4749/50000)⟩, ⟨146, false, (113567/200000)⟩, ⟨346, true, (5939/31250)⟩, ⟨268, true, (57411/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(3,9,6), 7, 4,5, false⟩, [26, 13, 107, 60, 113, 41, 105], ⟨457, true, (135247/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [6, 35, 36, 105, 119, 9], ⟨247, true, (18931/125000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [75, 100, 16, 101, 129, 54, 127], ⟨37, true, (347833/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,6, false⟩, [76, 101, 17, 102, 126, 124, 32], ⟨67, true, (52597/500000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 2,3, false⟩, [77, 102, 18, 103, 124, 123, 53], ⟨237, true, (153661/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 3,6, true⟩, [78, 103, 19, 104, 113, 42, 47], ⟨367, true, (67873/500000)⟩⟩, ⟨.polynomial 66, [124, 85], ⟨249, true, (386401/1000000)⟩⟩, ⟨.polynomial 67, [3, 40], ⟨35, true, (719697/1000000)⟩⟩]
def state13 : List Endpoint := [⟨35, true, (719697/1000000)⟩, ⟨249, true, (386401/1000000)⟩, ⟨367, true, (67873/500000)⟩, ⟨237, true, (153661/1000000)⟩, ⟨67, true, (52597/500000)⟩, ⟨37, true, (347833/1000000)⟩, ⟨247, true, (18931/125000)⟩, ⟨457, true, (135247/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨35, true, (719697/1000000)⟩, ⟨249, true, (386401/1000000)⟩, ⟨367, true, (67873/500000)⟩, ⟨237, true, (153661/1000000)⟩, ⟨67, true, (52597/500000)⟩, ⟨37, true, (347833/1000000)⟩, ⟨247, true, (18931/125000)⟩, ⟨457, true, (135247/1000000)⟩, ⟨137, false, (196139/500000)⟩, ⟨17, true, (13637/100000)⟩, ⟨478, true, (118771/1000000)⟩, ⟨79, true, (117637/500000)⟩, ⟨579, true, (4749/50000)⟩, ⟨146, false, (113567/200000)⟩, ⟨346, true, (5939/31250)⟩, ⟨268, true, (57411/500000)⟩, ⟨246, true, (34279/200000)⟩, ⟨236, true, (101207/1000000)⟩, ⟨69, false, (182369/500000)⟩, ⟨569, true, (49991/500000)⟩, ⟨27, false, (8959/20000)⟩, ⟨679, true, (15511/125000)⟩, ⟨179, true, (32963/200000)⟩, ⟨678, true, (63393/500000)⟩, ⟨278, true, (172179/1000000)⟩, ⟨578, true, (136349/1000000)⟩, ⟨169, true, (165189/1000000)⟩, ⟨568, false, (326591/500000)⟩, ⟨156, true, (202741/1000000)⟩, ⟨356, false, (564869/1000000)⟩, ⟨346, false, (67659/125000)⟩, ⟨69, true, (180741/1000000)⟩, ⟨56, true, (90413/500000)⟩, ⟨567, true, (107653/1000000)⟩, ⟨167, true, (129747/1000000)⟩, ⟨467, true, (25237/250000)⟩, ⟨368, true, (36507/250000)⟩, ⟨378, true, (18657/125000)⟩, ⟨78, true, (71839/500000)⟩, ⟨168, true, (1581/10000)⟩, ⟨137, true, (34493/250000)⟩, ⟨57, true, (181697/1000000)⟩, ⟨279, true, (125957/1000000)⟩, ⟨256, true, (25719/250000)⟩, ⟨46, true, (123817/1000000)⟩, ⟨59, true, (108567/1000000)⟩, ⟨149, true, (122233/1000000)⟩, ⟨248, true, (4399/40000)⟩, ⟨169, false, (385981/1000000)⟩, ⟨189, false, (36802063869/55000000000)⟩, ⟨149, false, (219961273/440000000)⟩, ⟨145, false, (419988319/800000000)⟩, ⟨139, false, (69/100)⟩, ⟨134, false, (86908937327/100000000000)⟩, ⟨345, false, (821840859/1562500000)⟩, ⟨129, false, (629178210873/1100000000000)⟩, ⟨128, false, (5083934969/6250000000)⟩, ⟨258, false, (378763439841/500000000000)⟩, ⟨125, false, (20645771637/25000000000)⟩, ⟨249, false, (10649824243/12500000000)⟩, ⟨124, false, (5443245371/6250000000)⟩, ⟨245, false, (67949375909/100000000000)⟩, ⟨239, false, (334619/500000)⟩, ⟨235, false, (334619/500000)⟩, ⟨89, false, (3347419181/3906250000)⟩, ⟨58, false, (52937752401/62500000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (181790472973/220000000000)⟩, ⟨38, false, (629311071473/1100000000000)⟩, ⟨35, false, (86671/100000)⟩, ⟨34, false, (82442468053/100000000000)⟩, ⟨29, false, (3096001193301/5500000000000)⟩, ⟨28, false, (3100700139201/5500000000000)⟩, ⟨23, false, (183862098073/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (739975193/1562500000)⟩, ⟨349, true, (51072963537/220000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (13329/100000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 30, 32, 33, 35, 36, 37, 38, 41, 42, 43, 45, 47, 64, 65, 66, 67, 69, 70, 71, 72, 73, 76, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 112, 113, 114, 115, 116, 117, 118, 119, 121, 122, 123, 124, 125, 127, 129, 130, 131, 132, 134, 135, 137, 138] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 68, [4, 21], ⟨39, true, (184033/250000)⟩⟩, ⟨.polynomial 68, [68, 5], ⟨679, false, (214277/1000000)⟩⟩, ⟨.polynomial 69, [90, 37], ⟨124, true, (350399/500000)⟩⟩, ⟨.polynomial 70, [101, 47, 19], ⟨24, true, (97053/250000)⟩⟩, ⟨.polynomial 71, [102, 36, 47], ⟨25, true, (188351/500000)⟩⟩, ⟨.polynomial 72, [103, 9, 93], ⟨27, true, (145597/500000)⟩⟩, ⟨.polynomial 73, [104, 37, 93], ⟨29, true, (366741/1000000)⟩⟩, ⟨.polynomial 74, [103, 51, 21], ⟨34, true, (81373/200000)⟩⟩]
def state14 : List Endpoint := [⟨34, true, (81373/200000)⟩, ⟨29, true, (366741/1000000)⟩, ⟨27, true, (145597/500000)⟩, ⟨25, true, (188351/500000)⟩, ⟨24, true, (97053/250000)⟩, ⟨124, true, (350399/500000)⟩, ⟨679, false, (214277/1000000)⟩, ⟨39, true, (184033/250000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 75, [104, 100, 44], ⟨38, true, (83007/250000)⟩⟩, ⟨.polynomial 76, [76, 20, 90], ⟨37, false, (498047/1000000)⟩⟩, ⟨.polynomial 76, [77, 15, 91], ⟨79, false, (24093/62500)⟩⟩, ⟨.polynomial 77, [106, 52, 18], ⟨45, true, (51243/125000)⟩⟩, ⟨.polynomial 78, [107, 21, 90], ⟨14, true, (32237/100000)⟩⟩, ⟨.polynomial 79, [54, 51, 38], ⟨58, true, (115431/250000)⟩⟩, ⟨.polynomial 80, [52, 25, 88], ⟨89, true, (29497/62500)⟩⟩, ⟨.polynomial 81, [32, 104, 97], ⟨123, true, (287207/1000000)⟩⟩]
def state15 : List Endpoint := [⟨123, true, (287207/1000000)⟩, ⟨89, true, (29497/62500)⟩, ⟨58, true, (115431/250000)⟩, ⟨14, true, (32237/100000)⟩, ⟨45, true, (51243/125000)⟩, ⟨79, false, (24093/62500)⟩, ⟨37, false, (498047/1000000)⟩, ⟨38, true, (83007/250000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 82, [19, 58, 97], ⟨239, true, (186309/500000)⟩⟩, ⟨.polynomial 83, [23, 107, 24], ⟨245, true, (75939/200000)⟩⟩, ⟨.polynomial 84, [61, 107, 46], ⟨125, true, (398617/1000000)⟩⟩, ⟨.polynomial 85, [109, 43, 44], ⟨258, true, (50191/125000)⟩⟩, ⟨.polynomial 86, [109, 108, 54], ⟨127, true, (315747/1000000)⟩⟩, ⟨.polynomial 87, [110, 36, 60], ⟨128, true, (182961/500000)⟩⟩, ⟨.polynomial 0, [111, 109, 48], ⟨129, true, (351189/1000000)⟩⟩, ⟨.polynomial 88, [52, 25, 56], ⟨357, false, (32147/100000)⟩⟩]
def state16 : List Endpoint := [⟨357, false, (32147/100000)⟩, ⟨129, true, (351189/1000000)⟩, ⟨128, true, (182961/500000)⟩, ⟨127, true, (315747/1000000)⟩, ⟨258, true, (50191/125000)⟩, ⟨125, true, (398617/1000000)⟩, ⟨245, true, (75939/200000)⟩, ⟨239, true, (186309/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 89, [64, 105, 46], ⟨139, true, (395787/1000000)⟩⟩, ⟨.polynomial 90, [27, 106, 46], ⟨369, true, (176417/500000)⟩⟩, ⟨.polynomial 91, [33, 61, 59], ⟨456, true, (42981/125000)⟩⟩, ⟨.polynomial 92, [105, 37, 102], ⟨148, true, (304771/1000000)⟩⟩, ⟨.polynomial 93, [61, 53, 51], ⟨568, true, (92697/250000)⟩⟩, ⟨.polynomial 94, [104, 51, 103], ⟨189, true, (70163/200000)⟩⟩, ⟨.polynomial 1, [30, 123, 127, 75, 97], ⟨15, true, (14707/125000)⟩⟩, ⟨.polynomial 95, [128, 16, 22, 124, 98], ⟨18, true, (196719/1000000)⟩⟩]
def state17 : List Endpoint := [⟨18, true, (196719/1000000)⟩, ⟨15, true, (14707/125000)⟩, ⟨189, true, (70163/200000)⟩, ⟨568, true, (92697/250000)⟩, ⟨148, true, (304771/1000000)⟩, ⟨456, true, (42981/125000)⟩, ⟨369, true, (176417/500000)⟩, ⟨139, true, (395787/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 96, [128, 43, 31, 36, 22], ⟨69, true, (199413/1000000)⟩⟩, ⟨.polynomial 3, [17, 80, 124, 30, 89], ⟨234, true, (14869/125000)⟩⟩, ⟨.polynomial 4, [31, 121, 35, 123, 89], ⟨246, true, (17677/100000)⟩⟩, ⟨.polynomial 5, [35, 120, 26, 121, 105], ⟨358, true, (134867/1000000)⟩⟩, ⟨.polynomial 97, [28, 117, 41, 120, 103], ⟨347, true, (143513/1000000)⟩⟩, ⟨.polynomial 7, [28, 121, 36, 122, 107], ⟨389, true, (35307/200000)⟩⟩, ⟨.polynomial 9, [4, 10, 35, 123, 91], ⟨248, true, (23341/200000)⟩⟩, ⟨.polynomial 98, [21, 85, 36, 118, 98], ⟨145, true, (130971/1000000)⟩⟩]
def state18 : List Endpoint := [⟨145, true, (130971/1000000)⟩, ⟨248, true, (23341/200000)⟩, ⟨389, true, (35307/200000)⟩, ⟨347, true, (143513/1000000)⟩, ⟨358, true, (134867/1000000)⟩, ⟨246, true, (17677/100000)⟩, ⟨234, true, (14869/125000)⟩, ⟨69, true, (199413/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 99, [37, 75, 5, 118, 53], ⟨247, true, (153537/1000000)⟩⟩, ⟨.polynomial 100, [41, 121, 29, 5, 106], ⟨345, true, (18037/125000)⟩⟩, ⟨.polynomial 10, [42, 121, 87, 0, 108], ⟨359, true, (59853/500000)⟩⟩, ⟨.polynomial 11, [25, 120, 24, 122, 94], ⟨259, true, (34469/250000)⟩⟩, ⟨.polynomial 13, [41, 121, 21, 4, 102], ⟨149, true, (26923/200000)⟩⟩, ⟨.polynomial 101, [134, 19, 132, 127, 93], ⟨236, true, (107421/1000000)⟩⟩, ⟨.polynomial 102, [40, 127, 51, 88, 35], ⟨237, true, (5747/31250)⟩⟩, ⟨.polynomial 103, [36, 23, 88, 128, 52], ⟨579, false, (307691/1000000)⟩⟩]
def state19 : List Endpoint := [⟨579, false, (307691/1000000)⟩, ⟨237, true, (5747/31250)⟩, ⟨236, true, (107421/1000000)⟩, ⟨149, true, (26923/200000)⟩, ⟨259, true, (34469/250000)⟩, ⟨359, true, (59853/500000)⟩, ⟨345, true, (18037/125000)⟩, ⟨247, true, (153537/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨579, false, (307691/1000000)⟩, ⟨237, true, (5747/31250)⟩, ⟨236, true, (107421/1000000)⟩, ⟨149, true, (26923/200000)⟩, ⟨259, true, (34469/250000)⟩, ⟨359, true, (59853/500000)⟩, ⟨247, true, (153537/1000000)⟩, ⟨248, true, (23341/200000)⟩, ⟨389, true, (35307/200000)⟩, ⟨347, true, (143513/1000000)⟩, ⟨358, true, (134867/1000000)⟩, ⟨234, true, (14869/125000)⟩, ⟨69, true, (199413/1000000)⟩, ⟨18, true, (196719/1000000)⟩, ⟨15, true, (14707/125000)⟩, ⟨189, true, (70163/200000)⟩, ⟨568, true, (92697/250000)⟩, ⟨148, true, (304771/1000000)⟩, ⟨456, true, (42981/125000)⟩, ⟨139, true, (395787/1000000)⟩, ⟨357, false, (32147/100000)⟩, ⟨129, true, (351189/1000000)⟩, ⟨128, true, (182961/500000)⟩, ⟨127, true, (315747/1000000)⟩, ⟨258, true, (50191/125000)⟩, ⟨125, true, (398617/1000000)⟩, ⟨245, true, (75939/200000)⟩, ⟨239, true, (186309/500000)⟩, ⟨89, true, (29497/62500)⟩, ⟨58, true, (115431/250000)⟩, ⟨14, true, (32237/100000)⟩, ⟨79, false, (24093/62500)⟩, ⟨37, false, (498047/1000000)⟩, ⟨38, true, (83007/250000)⟩, ⟨34, true, (81373/200000)⟩, ⟨29, true, (366741/1000000)⟩, ⟨27, true, (145597/500000)⟩, ⟨25, true, (188351/500000)⟩, ⟨24, true, (97053/250000)⟩, ⟨124, true, (350399/500000)⟩, ⟨679, false, (214277/1000000)⟩, ⟨39, true, (184033/250000)⟩, ⟨35, true, (719697/1000000)⟩, ⟨67, true, (52597/500000)⟩, ⟨37, true, (347833/1000000)⟩, ⟨457, true, (135247/1000000)⟩, ⟨137, false, (196139/500000)⟩, ⟨17, true, (13637/100000)⟩, ⟨478, true, (118771/1000000)⟩, ⟨79, true, (117637/500000)⟩, ⟨579, true, (4749/50000)⟩, ⟨69, false, (182369/500000)⟩, ⟨569, true, (49991/500000)⟩, ⟨27, false, (8959/20000)⟩, ⟨179, true, (32963/200000)⟩, ⟨578, true, (136349/1000000)⟩, ⟨568, false, (326591/500000)⟩, ⟨356, false, (564869/1000000)⟩, ⟨346, false, (67659/125000)⟩, ⟨567, true, (107653/1000000)⟩, ⟨378, true, (18657/125000)⟩, ⟨189, false, (36802063869/55000000000)⟩, ⟨149, false, (219961273/440000000)⟩, ⟨139, false, (69/100)⟩, ⟨134, false, (86908937327/100000000000)⟩, ⟨345, false, (821840859/1562500000)⟩, ⟨129, false, (629178210873/1100000000000)⟩, ⟨128, false, (5083934969/6250000000)⟩, ⟨258, false, (378763439841/500000000000)⟩, ⟨124, false, (5443245371/6250000000)⟩, ⟨245, false, (67949375909/100000000000)⟩, ⟨239, false, (334619/500000)⟩, ⟨235, false, (334619/500000)⟩, ⟨89, false, (3347419181/3906250000)⟩, ⟨58, false, (52937752401/62500000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (181790472973/220000000000)⟩, ⟨38, false, (629311071473/1100000000000)⟩, ⟨35, false, (86671/100000)⟩, ⟨34, false, (82442468053/100000000000)⟩, ⟨29, false, (3096001193301/5500000000000)⟩, ⟨28, false, (3100700139201/5500000000000)⟩, ⟨23, false, (183862098073/500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (739975193/1562500000)⟩, ⟨349, true, (51072963537/220000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked20 : references state19 [0, 1, 2, 3, 4, 5, 7, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 52, 53, 55, 56, 57, 58, 59, 60, 66, 67, 68, 70, 73, 75, 77, 78, 81, 85, 97, 98, 100, 101, 102, 103, 104, 105, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.polynomial 104, [31, 71, 35, 89, 41], ⟨279, false, (152063/500000)⟩⟩, ⟨.polynomial 15, [42, 86, 101, 6, 64], ⟨59, true, (14419/125000)⟩⟩, ⟨.polynomial 105, [28, 43, 89, 108, 6, 36, 80], ⟨249, true, (397193/1000000)⟩⟩, ⟨.polynomial 106, [100, 44, 53, 109, 7, 47, 81], ⟨279, true, (144513/1000000)⟩⟩, ⟨.polynomial 107, [28, 45, 88, 110, 8, 37, 82], ⟨289, true, (50479/125000)⟩⟩, ⟨.polynomial 21, [44, 104, 22, 110, 12, 106, 72], ⟨46, true, (12831/100000)⟩⟩, ⟨.polynomial 108, [21, 109, 14, 107, 25, 105, 57], ⟨138, true, (235379/1000000)⟩⟩, ⟨.polynomial 109, [24, 51, 0, 109, 100, 54, 71], ⟨78, true, (161757/1000000)⟩⟩]
def state20 : List Endpoint := [⟨78, true, (161757/1000000)⟩, ⟨138, true, (235379/1000000)⟩, ⟨46, true, (12831/100000)⟩, ⟨289, true, (50479/125000)⟩, ⟨279, true, (144513/1000000)⟩, ⟨249, true, (397193/1000000)⟩, ⟨59, true, (14419/125000)⟩, ⟨279, false, (152063/500000)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 22, [104, 36, 102, 21, 29, 107, 89], ⟨169, true, (84119/500000)⟩⟩, ⟨.polynomial 24, [92, 50, 69, 109, 2, 58, 82], ⟨137, true, (160711/1000000)⟩⟩, ⟨.polynomial 26, [40, 107, 96, 47, 112, 35, 80], ⟨17, true, (37559/250000)⟩⟩, ⟨.polynomial 29, [53, 105, 16, 116, 9, 13, 87], ⟨256, true, (27367/250000)⟩⟩, ⟨.polynomial 110, [72, 117, 4, 14, 45, 107, 44], ⟨268, true, (62379/500000)⟩⟩, ⟨.polynomial 111, [98, 19, 16, 110, 100, 36, 12], ⟨145, true, (46167/250000)⟩⟩, ⟨.polynomial 112, [48, 108, 8, 41, 117, 11, 94], ⟨346, true, (8711/40000)⟩⟩, ⟨.polynomial 31, [118, 11, 58, 42, 59, 109, 95], ⟨367, true, (6039/40000)⟩⟩]
def state21 : List Endpoint := [⟨367, true, (6039/40000)⟩, ⟨346, true, (8711/40000)⟩, ⟨145, true, (46167/250000)⟩, ⟨268, true, (62379/500000)⟩, ⟨256, true, (27367/250000)⟩, ⟨17, true, (37559/250000)⟩, ⟨137, true, (160711/1000000)⟩, ⟨169, true, (84119/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 32, [119, 11, 115, 43, 49, 110, 96], ⟨368, true, (36627/200000)⟩⟩, ⟨.polynomial 113, [3, 106, 102, 26, 104, 7, 37], ⟨149, true, (70717/500000)⟩⟩, ⟨.polynomial 34, [56, 107, 120, 45, 54, 110, 94], ⟨247, true, (83719/500000)⟩⟩, ⟨.polynomial 35, [56, 108, 116, 60, 55, 24, 90], ⟨57, true, (206729/1000000)⟩⟩, ⟨.polynomial 37, [45, 109, 43, 25, 117, 39, 91], ⟨157, true, (16687/100000)⟩⟩, ⟨.polynomial 38, [44, 29, 104, 48, 43, 110, 84], ⟨278, true, (7213/40000)⟩⟩, ⟨.polynomial 114, [64, 70, 32, 124, 55, 67, 96], ⟨347, true, (21093/125000)⟩⟩, ⟨.polynomial 115, [0, 75, 112, 41, 115, 82, 80], ⟨479, true, (65361/500000)⟩⟩]
def state22 : List Endpoint := [⟨479, true, (65361/500000)⟩, ⟨347, true, (21093/125000)⟩, ⟨278, true, (7213/40000)⟩, ⟨157, true, (16687/100000)⟩, ⟨57, true, (206729/1000000)⟩, ⟨247, true, (83719/500000)⟩, ⟨149, true, (70717/500000)⟩, ⟨368, true, (36627/200000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨479, true, (65361/500000)⟩, ⟨278, true, (7213/40000)⟩, ⟨157, true, (16687/100000)⟩, ⟨57, true, (206729/1000000)⟩, ⟨247, true, (83719/500000)⟩, ⟨149, true, (70717/500000)⟩, ⟨368, true, (36627/200000)⟩, ⟨367, true, (6039/40000)⟩, ⟨346, true, (8711/40000)⟩, ⟨145, true, (46167/250000)⟩, ⟨268, true, (62379/500000)⟩, ⟨256, true, (27367/250000)⟩, ⟨17, true, (37559/250000)⟩, ⟨169, true, (84119/500000)⟩, ⟨46, true, (12831/100000)⟩, ⟨279, true, (144513/1000000)⟩, ⟨59, true, (14419/125000)⟩, ⟨579, false, (307691/1000000)⟩, ⟨237, true, (5747/31250)⟩, ⟨236, true, (107421/1000000)⟩, ⟨259, true, (34469/250000)⟩, ⟨359, true, (59853/500000)⟩, ⟨389, true, (35307/200000)⟩, ⟨358, true, (134867/1000000)⟩, ⟨234, true, (14869/125000)⟩, ⟨69, true, (199413/1000000)⟩, ⟨15, true, (14707/125000)⟩, ⟨568, true, (92697/250000)⟩, ⟨148, true, (304771/1000000)⟩, ⟨456, true, (42981/125000)⟩, ⟨127, true, (315747/1000000)⟩, ⟨58, true, (115431/250000)⟩, ⟨37, false, (498047/1000000)⟩, ⟨38, true, (83007/250000)⟩, ⟨34, true, (81373/200000)⟩, ⟨124, true, (350399/500000)⟩, ⟨679, false, (214277/1000000)⟩, ⟨39, true, (184033/250000)⟩, ⟨35, true, (719697/1000000)⟩, ⟨67, true, (52597/500000)⟩, ⟨457, true, (135247/1000000)⟩, ⟨137, false, (196139/500000)⟩, ⟨478, true, (118771/1000000)⟩, ⟨79, true, (117637/500000)⟩, ⟨579, true, (4749/50000)⟩, ⟨569, true, (49991/500000)⟩, ⟨27, false, (8959/20000)⟩, ⟨179, true, (32963/200000)⟩, ⟨578, true, (136349/1000000)⟩, ⟨568, false, (326591/500000)⟩, ⟨356, false, (564869/1000000)⟩, ⟨346, false, (67659/125000)⟩, ⟨567, true, (107653/1000000)⟩, ⟨378, true, (18657/125000)⟩, ⟨189, false, (36802063869/55000000000)⟩, ⟨149, false, (219961273/440000000)⟩, ⟨139, false, (69/100)⟩, ⟨345, false, (821840859/1562500000)⟩, ⟨129, false, (629178210873/1100000000000)⟩, ⟨258, false, (378763439841/500000000000)⟩, ⟨124, false, (5443245371/6250000000)⟩, ⟨245, false, (67949375909/100000000000)⟩, ⟨239, false, (334619/500000)⟩, ⟨235, false, (334619/500000)⟩, ⟨89, false, (3347419181/3906250000)⟩, ⟨58, false, (52937752401/62500000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (181790472973/220000000000)⟩, ⟨38, false, (629311071473/1100000000000)⟩, ⟨35, false, (86671/100000)⟩, ⟨34, false, (82442468053/100000000000)⟩, ⟨29, false, (3096001193301/5500000000000)⟩, ⟨28, false, (3100700139201/5500000000000)⟩, ⟨23, false, (183862098073/500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (739975193/1562500000)⟩, ⟨349, true, (51072963537/220000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 18, 20, 22, 24, 25, 26, 28, 29, 32, 34, 35, 36, 38, 40, 41, 42, 47, 53, 56, 57, 58, 63, 64, 65, 66, 67, 69, 70, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 116, [53, 45, 22, 52, 80, 27, 50], ⟨789, true, (121109/1000000)⟩⟩, ⟨.polynomial 117, [35, 75, 85, 13, 34, 78, 42], ⟨48, true, (210791/1000000)⟩⟩, ⟨.polynomial 118, [35, 49, 24, 14, 39, 76, 66], ⟨137, true, (174697/1000000)⟩⟩, ⟨.polynomial 119, [27, 77, 87, 33, 92, 80, 44], ⟨248, true, (25021/200000)⟩⟩, ⟨.polynomial 40, [25, 43, 20, 11, 41, 56, 73], ⟨679, true, (15757/125000)⟩⟩, ⟨.polynomial 42, [100, 4, 96, 58, 42, 79, 61], ⟨78, true, (33661/200000)⟩⟩, ⟨.polynomial 120, [29, 49, 37, 86, 39, 50, 75], ⟨789, true, (6127/50000)⟩⟩, ⟨.polynomial 43, [103, 97, 17], ⟨28, true, (155379/500000)⟩⟩]
def state23 : List Endpoint := [⟨28, true, (155379/500000)⟩, ⟨789, true, (6127/50000)⟩, ⟨78, true, (33661/200000)⟩, ⟨679, true, (15757/125000)⟩, ⟨248, true, (25021/200000)⟩, ⟨137, true, (174697/1000000)⟩, ⟨48, true, (210791/1000000)⟩, ⟨789, true, (121109/1000000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 121, [104, 33, 93], ⟨29, true, (385413/1000000)⟩⟩, ⟨.polynomial 44, [103, 23, 17], ⟨34, true, (87817/200000)⟩⟩, ⟨.polynomial 45, [104, 49, 17], ⟨37, true, (349169/1000000)⟩⟩, ⟨.polynomial 46, [105, 101, 17], ⟨38, true, (73827/200000)⟩⟩, ⟨.polynomial 48, [105, 15, 52], ⟨45, true, (13593/31250)⟩⟩, ⟨.polynomial 49, [106, 25, 90], ⟨14, true, (84059/250000)⟩⟩, ⟨.polynomial 50, [17, 8, 62], ⟨58, true, (511383/1000000)⟩⟩, ⟨.polynomial 51, [9, 58, 8], ⟨89, true, (526119/1000000)⟩⟩]
def state24 : List Endpoint := [⟨89, true, (526119/1000000)⟩, ⟨58, true, (511383/1000000)⟩, ⟨14, true, (84059/250000)⟩, ⟨45, true, (13593/31250)⟩, ⟨38, true, (73827/200000)⟩, ⟨37, true, (349169/1000000)⟩, ⟨34, true, (87817/200000)⟩, ⟨29, true, (385413/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 122, [35, 103, 97], ⟨123, true, (293421/1000000)⟩⟩, ⟨.polynomial 52, [35, 32, 97], ⟨239, true, (421417/1000000)⟩⟩, ⟨.polynomial 53, [22, 33, 18], ⟨249, true, (442673/1000000)⟩⟩, ⟨.polynomial 54, [107, 20, 67], ⟨258, true, (204837/500000)⟩⟩, ⟨.polynomial 57, [107, 105, 33], ⟨129, true, (177119/500000)⟩⟩, ⟨.polynomial 59, [18, 101, 68], ⟨139, true, (6758/15625)⟩⟩, ⟨.polynomial 60, [29, 102, 17], ⟨369, true, (370031/1000000)⟩⟩, ⟨.polynomial 62, [25, 71, 97], ⟨158, true, (396219/1000000)⟩⟩]
def state25 : List Endpoint := [⟨158, true, (396219/1000000)⟩, ⟨369, true, (370031/1000000)⟩, ⟨139, true, (6758/15625)⟩, ⟨129, true, (177119/500000)⟩, ⟨258, true, (204837/500000)⟩, ⟨249, true, (442673/1000000)⟩, ⟨239, true, (421417/1000000)⟩, ⟨123, true, (293421/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 63, [98, 71, 17], ⟨189, true, (76071/200000)⟩⟩, ⟨.polynomial 64, [13, 57], ⟨378, true, (189421/1000000)⟩⟩, ⟨.polynomial 123, [62, 43], ⟨569, false, (306449/1000000)⟩⟩, ⟨.polynomial 124, [56, 77], ⟨345, true, (30797/200000)⟩⟩, ⟨.polynomial 65, [56, 82], ⟨489, true, (4217/40000)⟩⟩, ⟨.polynomial 125, [38], ⟨134, false, (203833/250000)⟩⟩, ⟨.polynomial 126, [2], ⟨135, false, (169203/200000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 5,9, false⟩, [77, 117, 70, 127, 47, 51, 75], ⟨569, true, (54641/500000)⟩⟩]
def state26 : List Endpoint := [⟨569, true, (54641/500000)⟩, ⟨135, false, (169203/200000)⟩, ⟨134, false, (203833/250000)⟩, ⟨489, true, (4217/40000)⟩, ⟨345, true, (30797/200000)⟩, ⟨569, false, (306449/1000000)⟩, ⟨378, true, (189421/1000000)⟩, ⟨189, true, (76071/200000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [104, 42, 122, 128, 125, 36, 74], ⟨467, true, (10953/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [105, 43, 123, 129, 45, 63, 107], ⟨167, true, (14241/100000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [105, 119, 59, 130, 37, 122, 78], ⟨567, true, (28029/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [103, 41, 125, 129, 73, 20], ⟨56, true, (100061/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,9, true⟩, [104, 42, 126, 130, 73, 20], ⟨69, true, (205189/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [105, 43, 127, 131, 106, 60], ⟨356, false, (140751/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [106, 44, 128, 132, 64, 120, 14], ⟨156, true, (110399/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [107, 45, 129, 133, 130, 17, 14], ⟨169, true, (97451/500000)⟩⟩]
def state27 : List Endpoint := [⟨169, true, (97451/500000)⟩, ⟨156, true, (110399/500000)⟩, ⟨356, false, (140751/250000)⟩, ⟨69, true, (205189/1000000)⟩, ⟨56, true, (100061/500000)⟩, ⟨567, true, (28029/250000)⟩, ⟨167, true, (14241/100000)⟩, ⟨467, true, (10953/100000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨169, true, (97451/500000)⟩, ⟨156, true, (110399/500000)⟩, ⟨356, false, (140751/250000)⟩, ⟨69, true, (205189/1000000)⟩, ⟨56, true, (100061/500000)⟩, ⟨567, true, (28029/250000)⟩, ⟨167, true, (14241/100000)⟩, ⟨467, true, (10953/100000)⟩, ⟨569, true, (54641/500000)⟩, ⟨135, false, (169203/200000)⟩, ⟨134, false, (203833/250000)⟩, ⟨489, true, (4217/40000)⟩, ⟨345, true, (30797/200000)⟩, ⟨569, false, (306449/1000000)⟩, ⟨378, true, (189421/1000000)⟩, ⟨369, true, (370031/1000000)⟩, ⟨139, true, (6758/15625)⟩, ⟨129, true, (177119/500000)⟩, ⟨258, true, (204837/500000)⟩, ⟨249, true, (442673/1000000)⟩, ⟨239, true, (421417/1000000)⟩, ⟨123, true, (293421/1000000)⟩, ⟨14, true, (84059/250000)⟩, ⟨45, true, (13593/31250)⟩, ⟨38, true, (73827/200000)⟩, ⟨37, true, (349169/1000000)⟩, ⟨34, true, (87817/200000)⟩, ⟨29, true, (385413/1000000)⟩, ⟨28, true, (155379/500000)⟩, ⟨789, true, (6127/50000)⟩, ⟨78, true, (33661/200000)⟩, ⟨248, true, (25021/200000)⟩, ⟨137, true, (174697/1000000)⟩, ⟨48, true, (210791/1000000)⟩, ⟨479, true, (65361/500000)⟩, ⟨157, true, (16687/100000)⟩, ⟨57, true, (206729/1000000)⟩, ⟨247, true, (83719/500000)⟩, ⟨149, true, (70717/500000)⟩, ⟨367, true, (6039/40000)⟩, ⟨256, true, (27367/250000)⟩, ⟨17, true, (37559/250000)⟩, ⟨46, true, (12831/100000)⟩, ⟨279, true, (144513/1000000)⟩, ⟨59, true, (14419/125000)⟩, ⟨259, true, (34469/250000)⟩, ⟨359, true, (59853/500000)⟩, ⟨389, true, (35307/200000)⟩, ⟨358, true, (134867/1000000)⟩, ⟨568, true, (92697/250000)⟩, ⟨148, true, (304771/1000000)⟩, ⟨456, true, (42981/125000)⟩, ⟨127, true, (315747/1000000)⟩, ⟨124, true, (350399/500000)⟩, ⟨39, true, (184033/250000)⟩, ⟨35, true, (719697/1000000)⟩, ⟨79, true, (117637/500000)⟩, ⟨568, false, (326591/500000)⟩, ⟨346, false, (67659/125000)⟩, ⟨189, false, (36802063869/55000000000)⟩, ⟨149, false, (219961273/440000000)⟩, ⟨139, false, (69/100)⟩, ⟨345, false, (821840859/1562500000)⟩, ⟨129, false, (629178210873/1100000000000)⟩, ⟨258, false, (378763439841/500000000000)⟩, ⟨124, false, (5443245371/6250000000)⟩, ⟨245, false, (67949375909/100000000000)⟩, ⟨239, false, (334619/500000)⟩, ⟨235, false, (334619/500000)⟩, ⟨89, false, (3347419181/3906250000)⟩, ⟨58, false, (52937752401/62500000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (181790472973/220000000000)⟩, ⟨38, false, (629311071473/1100000000000)⟩, ⟨35, false, (86671/100000)⟩, ⟨34, false, (82442468053/100000000000)⟩, ⟨29, false, (3096001193301/5500000000000)⟩, ⟨28, false, (3100700139201/5500000000000)⟩, ⟨23, false, (183862098073/500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (51072963537/220000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 23, 26, 27, 28, 29, 30, 31, 32, 33, 34, 36, 37, 38, 40, 42, 43, 44, 45, 47, 51, 52, 54, 55, 56, 60, 61, 62, 63, 67, 68, 69, 70, 75, 77, 78, 83, 89, 91, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 123, 124, 125, 126, 127, 128, 130, 131, 132, 133, 134, 135, 136, 137] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 0,9, false⟩, [72, 15, 3, 97, 72], ⟨69, false, (36329/100000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 3,4, false⟩, [73, 16, 4, 98, 27, 88], ⟨346, true, (6961/31250)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 3,8, false⟩, [74, 17, 5, 99, 26, 49], ⟨368, true, (185169/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 3,9, true⟩, [75, 18, 6, 100, 75], ⟨369, false, (132033/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [76, 19, 7, 101, 37, 92, 15], ⟨468, true, (29429/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 2,3, false⟩, [77, 90, 61, 30, 105, 25], ⟨237, true, (9427/50000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 2,9, false⟩, [78, 91, 62, 31, 33, 73], ⟨279, false, (66937/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 3,5, false⟩, [79, 92, 63, 32, 62, 53], ⟨357, true, (65791/500000)⟩⟩]
def state28 : List Endpoint := [⟨357, true, (65791/500000)⟩, ⟨279, false, (66937/250000)⟩, ⟨237, true, (9427/50000)⟩, ⟨468, true, (29429/200000)⟩, ⟨369, false, (132033/250000)⟩, ⟨368, true, (185169/1000000)⟩, ⟨346, true, (6961/31250)⟩, ⟨69, false, (36329/100000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [80, 93, 64, 33, 31, 20, 91], ⟨457, true, (37213/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,8, false⟩, [80, 0, 45, 105, 37, 40, 27], ⟨278, true, (20351/100000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [81, 1, 46, 106, 103, 5, 59], ⟨678, true, (146663/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [79, 3, 103, 5, 28, 27, 92], ⟨179, true, (191543/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 6,9, true⟩, [80, 4, 104, 6, 101, 27, 20], ⟨679, true, (34021/250000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 0,2, true⟩, [80, 98, 56, 7, 91, 89], ⟨27, false, (221269/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [79, 96, 66, 51, 59, 97, 95], ⟨579, true, (1528/15625)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,3, false⟩, [78, 15, 104, 106, 36, 35], ⟨236, true, (116227/1000000)⟩⟩]
def state29 : List Endpoint := [⟨236, true, (116227/1000000)⟩, ⟨579, true, (1528/15625)⟩, ⟨27, false, (221269/500000)⟩, ⟨679, true, (34021/250000)⟩, ⟨179, true, (191543/1000000)⟩, ⟨678, true, (146663/1000000)⟩, ⟨278, true, (20351/100000)⟩, ⟨457, true, (37213/250000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [79, 16, 105, 107, 69, 35], ⟨246, true, (581/3125)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [80, 17, 106, 108, 82, 55], ⟨146, false, (564713/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [27, 53, 50, 10, 106, 102, 68], ⟨478, true, (125937/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,9, true⟩, [21, 24, 58, 11, 73, 63, 22], ⟨79, true, (259969/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 0,8, true⟩, [16, 7, 105, 59, 44, 113, 89], ⟨78, false, (18687/50000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 3,1, false⟩, [17, 8, 106, 60, 107, 82], ⟨137, false, (46791/125000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 4,5, false⟩, [18, 9, 107, 61, 34, 73, 105], ⟨457, true, (76443/500000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 5,8, true⟩, [19, 10, 108, 62, 71, 72, 103], ⟨578, true, (2386/15625)⟩⟩]
def state30 : List Endpoint := [⟨578, true, (2386/15625)⟩, ⟨457, true, (76443/500000)⟩, ⟨137, false, (46791/125000)⟩, ⟨78, false, (18687/50000)⟩, ⟨79, true, (259969/1000000)⟩, ⟨478, true, (125937/1000000)⟩, ⟨146, false, (564713/1000000)⟩, ⟨246, true, (581/3125)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨578, true, (2386/15625)⟩, ⟨457, true, (76443/500000)⟩, ⟨137, false, (46791/125000)⟩, ⟨78, false, (18687/50000)⟩, ⟨79, true, (259969/1000000)⟩, ⟨478, true, (125937/1000000)⟩, ⟨146, false, (564713/1000000)⟩, ⟨246, true, (581/3125)⟩, ⟨236, true, (116227/1000000)⟩, ⟨579, true, (1528/15625)⟩, ⟨27, false, (221269/500000)⟩, ⟨679, true, (34021/250000)⟩, ⟨179, true, (191543/1000000)⟩, ⟨678, true, (146663/1000000)⟩, ⟨278, true, (20351/100000)⟩, ⟨279, false, (66937/250000)⟩, ⟨237, true, (9427/50000)⟩, ⟨369, false, (132033/250000)⟩, ⟨368, true, (185169/1000000)⟩, ⟨346, true, (6961/31250)⟩, ⟨69, false, (36329/100000)⟩, ⟨169, true, (97451/500000)⟩, ⟨156, true, (110399/500000)⟩, ⟨69, true, (205189/1000000)⟩, ⟨56, true, (100061/500000)⟩, ⟨567, true, (28029/250000)⟩, ⟨167, true, (14241/100000)⟩, ⟨467, true, (10953/100000)⟩, ⟨134, false, (203833/250000)⟩, ⟨345, true, (30797/200000)⟩, ⟨569, false, (306449/1000000)⟩, ⟨378, true, (189421/1000000)⟩, ⟨249, true, (442673/1000000)⟩, ⟨14, true, (84059/250000)⟩, ⟨38, true, (73827/200000)⟩, ⟨789, true, (6127/50000)⟩, ⟨78, true, (33661/200000)⟩, ⟨137, true, (174697/1000000)⟩, ⟨479, true, (65361/500000)⟩, ⟨57, true, (206729/1000000)⟩, ⟨256, true, (27367/250000)⟩, ⟨17, true, (37559/250000)⟩, ⟨46, true, (12831/100000)⟩, ⟨279, true, (144513/1000000)⟩, ⟨59, true, (14419/125000)⟩, ⟨39, true, (184033/250000)⟩, ⟨568, false, (326591/500000)⟩, ⟨346, false, (67659/125000)⟩, ⟨189, false, (36802063869/55000000000)⟩, ⟨149, false, (219961273/440000000)⟩, ⟨139, false, (69/100)⟩, ⟨345, false, (821840859/1562500000)⟩, ⟨129, false, (629178210873/1100000000000)⟩, ⟨258, false, (378763439841/500000000000)⟩, ⟨124, false, (5443245371/6250000000)⟩, ⟨245, false, (67949375909/100000000000)⟩, ⟨239, false, (334619/500000)⟩, ⟨235, false, (334619/500000)⟩, ⟨89, false, (3347419181/3906250000)⟩, ⟨58, false, (52937752401/62500000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (181790472973/220000000000)⟩, ⟨38, false, (629311071473/1100000000000)⟩, ⟨35, false, (86671/100000)⟩, ⟨34, false, (82442468053/100000000000)⟩, ⟨29, false, (3096001193301/5500000000000)⟩, ⟨28, false, (3100700139201/5500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (51072963537/220000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 20, 21, 22, 23, 24, 25, 27, 28, 29, 30, 31, 34, 36, 37, 38, 43, 46, 48, 53, 54, 56, 58, 60, 64, 65, 66, 67, 68, 78, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(5,6,8), 7, 3,4, true⟩, [46, 13, 0, 25, 51, 47, 75], ⟨347, false, (53621/125000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [49, 36, 13, 68, 86, 35, 46], ⟨37, true, (368337/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,6, false⟩, [50, 37, 14, 69, 84, 82, 25], ⟨67, true, (6787/62500)⟩⟩, ⟨.polynomial 67, [0, 28], ⟨35, true, (363779/500000)⟩⟩, ⟨.polynomial 68, [1, 15], ⟨39, true, (375763/500000)⟩⟩, ⟨.polynomial 69, [82, 32], ⟨124, true, (35469/50000)⟩⟩, ⟨.polynomial 70, [92, 48, 13], ⟨24, true, (40723/100000)⟩⟩, ⟨.polynomial 71, [93, 31, 47], ⟨25, true, (40259/100000)⟩⟩]
def state31 : List Endpoint := [⟨25, true, (40259/100000)⟩, ⟨24, true, (40723/100000)⟩, ⟨124, true, (35469/50000)⟩, ⟨39, true, (375763/500000)⟩, ⟨35, true, (363779/500000)⟩, ⟨67, true, (6787/62500)⟩, ⟨37, true, (368337/1000000)⟩, ⟨347, false, (53621/125000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 72, [94, 5, 85], ⟨27, true, (4603/15625)⟩⟩, ⟨.polynomial 74, [93, 51, 28], ⟨34, true, (222031/500000)⟩⟩, ⟨.polynomial 75, [94, 90, 28], ⟨38, true, (371169/1000000)⟩⟩, ⟨.polynomial 76, [72, 15, 83], ⟨37, false, (59169/125000)⟩⟩, ⟨.polynomial 76, [73, 10, 84], ⟨79, false, (45623/125000)⟩⟩, ⟨.polynomial 77, [96, 52, 14], ⟨45, true, (90523/200000)⟩⟩, ⟨.polynomial 79, [53, 50, 14], ⟨58, true, (263869/500000)⟩⟩, ⟨.polynomial 81, [23, 93, 88], ⟨123, true, (302227/1000000)⟩⟩]
def state32 : List Endpoint := [⟨123, true, (302227/1000000)⟩, ⟨58, true, (263869/500000)⟩, ⟨45, true, (90523/200000)⟩, ⟨79, false, (45623/125000)⟩, ⟨37, false, (59169/125000)⟩, ⟨38, true, (371169/1000000)⟩, ⟨34, true, (222031/500000)⟩, ⟨27, true, (4603/15625)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 82, [32, 59, 88], ⟨239, true, (426053/1000000)⟩⟩, ⟨.polynomial 84, [57, 95, 39], ⟨125, true, (211633/500000)⟩⟩, ⟨.polynomial 86, [96, 95, 44], ⟨127, true, (32841/100000)⟩⟩, ⟨.polynomial 0, [97, 95, 40], ⟨129, true, (190451/500000)⟩⟩, ⟨.polynomial 127, [34, 63, 55], ⟨289, true, (470563/1000000)⟩⟩, ⟨.polynomial 89, [58, 93, 33], ⟨139, true, (11481/25000)⟩⟩, ⟨.polynomial 92, [91, 27, 89], ⟨148, true, (311937/1000000)⟩⟩, ⟨.polynomial 128, [50, 61, 34], ⟨469, true, (23521/62500)⟩⟩]
def state33 : List Endpoint := [⟨469, true, (23521/62500)⟩, ⟨148, true, (311937/1000000)⟩, ⟨139, true, (11481/25000)⟩, ⟨289, true, (470563/1000000)⟩, ⟨129, true, (190451/500000)⟩, ⟨127, true, (32841/100000)⟩, ⟨125, true, (211633/500000)⟩, ⟨239, true, (426053/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 93, [49, 24, 37], ⟨568, true, (411483/1000000)⟩⟩, ⟨.polynomial 94, [92, 37, 60], ⟨189, true, (407083/1000000)⟩⟩, ⟨.polynomial 1, [22, 107, 111, 70, 87], ⟨15, true, (1888/15625)⟩⟩, ⟨.polynomial 129, [23, 24, 111, 66, 15], ⟨56, true, (8301/40000)⟩⟩, ⟨.polynomial 130, [113, 25, 112, 69, 16], ⟨16, true, (46761/500000)⟩⟩, ⟨.polynomial 96, [113, 33, 24, 26, 17], ⟨69, true, (55871/250000)⟩⟩, ⟨.polynomial 131, [14, 106, 13, 108, 82], ⟨236, true, (118413/1000000)⟩⟩, ⟨.polynomial 4, [25, 107, 63, 109, 83], ⟨246, true, (37463/200000)⟩⟩]
def state34 : List Endpoint := [⟨246, true, (37463/200000)⟩, ⟨236, true, (118413/1000000)⟩, ⟨69, true, (55871/250000)⟩, ⟨16, true, (46761/500000)⟩, ⟨56, true, (8301/40000)⟩, ⟨15, true, (1888/15625)⟩, ⟨189, true, (407083/1000000)⟩, ⟨568, true, (411483/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 5, [28, 107, 21, 61, 96], ⟨358, true, (151399/1000000)⟩⟩, ⟨.polynomial 7, [22, 107, 28, 108, 97], ⟨389, true, (94647/500000)⟩⟩, ⟨.polynomial 99, [28, 61, 2, 103, 40], ⟨247, true, (168437/1000000)⟩⟩, ⟨.polynomial 100, [31, 106, 21, 2, 94], ⟨345, true, (40197/250000)⟩⟩, ⟨.polynomial 10, [32, 106, 80, 0, 96], ⟨359, true, (62471/500000)⟩⟩, ⟨.polynomial 102, [28, 109, 35, 80, 24], ⟨237, true, (27613/125000)⟩⟩, ⟨.polynomial 103, [36, 47, 77, 110, 25], ⟨357, true, (75683/500000)⟩⟩, ⟨.polynomial 15, [34, 107, 120, 2, 89], ⟨59, true, (29533/250000)⟩⟩]
def state35 : List Endpoint := [⟨59, true, (29533/250000)⟩, ⟨357, true, (75683/500000)⟩, ⟨237, true, (27613/125000)⟩, ⟨359, true, (62471/500000)⟩, ⟨345, true, (40197/250000)⟩, ⟨247, true, (168437/1000000)⟩, ⟨389, true, (94647/500000)⟩, ⟨358, true, (151399/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨59, true, (29533/250000)⟩, ⟨357, true, (75683/500000)⟩, ⟨237, true, (27613/125000)⟩, ⟨247, true, (168437/1000000)⟩, ⟨389, true, (94647/500000)⟩, ⟨358, true, (151399/1000000)⟩, ⟨246, true, (37463/200000)⟩, ⟨236, true, (118413/1000000)⟩, ⟨69, true, (55871/250000)⟩, ⟨16, true, (46761/500000)⟩, ⟨56, true, (8301/40000)⟩, ⟨15, true, (1888/15625)⟩, ⟨189, true, (407083/1000000)⟩, ⟨568, true, (411483/1000000)⟩, ⟨469, true, (23521/62500)⟩, ⟨148, true, (311937/1000000)⟩, ⟨139, true, (11481/25000)⟩, ⟨289, true, (470563/1000000)⟩, ⟨129, true, (190451/500000)⟩, ⟨127, true, (32841/100000)⟩, ⟨125, true, (211633/500000)⟩, ⟨239, true, (426053/1000000)⟩, ⟨123, true, (302227/1000000)⟩, ⟨58, true, (263869/500000)⟩, ⟨79, false, (45623/125000)⟩, ⟨37, false, (59169/125000)⟩, ⟨38, true, (371169/1000000)⟩, ⟨34, true, (222031/500000)⟩, ⟨27, true, (4603/15625)⟩, ⟨25, true, (40259/100000)⟩, ⟨24, true, (40723/100000)⟩, ⟨124, true, (35469/50000)⟩, ⟨39, true, (375763/500000)⟩, ⟨35, true, (363779/500000)⟩, ⟨67, true, (6787/62500)⟩, ⟨37, true, (368337/1000000)⟩, ⟨347, false, (53621/125000)⟩, ⟨578, true, (2386/15625)⟩, ⟨457, true, (76443/500000)⟩, ⟨137, false, (46791/125000)⟩, ⟨78, false, (18687/50000)⟩, ⟨79, true, (259969/1000000)⟩, ⟨579, true, (1528/15625)⟩, ⟨27, false, (221269/500000)⟩, ⟨179, true, (191543/1000000)⟩, ⟨279, false, (66937/250000)⟩, ⟨369, false, (132033/250000)⟩, ⟨69, false, (36329/100000)⟩, ⟨169, true, (97451/500000)⟩, ⟨567, true, (28029/250000)⟩, ⟨134, false, (203833/250000)⟩, ⟨569, false, (306449/1000000)⟩, ⟨378, true, (189421/1000000)⟩, ⟨249, true, (442673/1000000)⟩, ⟨14, true, (84059/250000)⟩, ⟨57, true, (206729/1000000)⟩, ⟨17, true, (37559/250000)⟩, ⟨189, false, (36802063869/55000000000)⟩, ⟨149, false, (219961273/440000000)⟩, ⟨139, false, (69/100)⟩, ⟨258, false, (378763439841/500000000000)⟩, ⟨124, false, (5443245371/6250000000)⟩, ⟨245, false, (67949375909/100000000000)⟩, ⟨239, false, (334619/500000)⟩, ⟨235, false, (334619/500000)⟩, ⟨89, false, (3347419181/3906250000)⟩, ⟨58, false, (52937752401/62500000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (181790472973/220000000000)⟩, ⟨38, false, (629311071473/1100000000000)⟩, ⟨35, false, (86671/100000)⟩, ⟨29, false, (3096001193301/5500000000000)⟩, ⟨28, false, (3100700139201/5500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (51072963537/220000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 49, 50, 52, 55, 57, 60, 61, 65, 68, 70, 71, 72, 73, 79, 81, 88, 89, 90, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 123, 124, 126, 127] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 132, [53, 74, 18, 76, 58], ⟨259, true, (153211/1000000)⟩⟩, ⟨.polynomial 133, [81, 75, 17, 77, 59], ⟨359, true, (128621/1000000)⟩⟩, ⟨.polynomial 134, [78, 50, 16, 76, 53], ⟨149, true, (173357/1000000)⟩⟩, ⟨.polynomial 106, [88, 35, 45, 94, 2, 38, 73], ⟨279, true, (31249/200000)⟩⟩, ⟨.polynomial 108, [16, 93, 8, 13, 20, 90, 51], ⟨138, true, (270503/1000000)⟩⟩, ⟨.polynomial 135, [82, 40, 10, 93, 86, 60, 45], ⟨345, true, (18077/100000)⟩⟩, ⟨.polynomial 109, [21, 41, 1, 94, 87, 62, 56], ⟨78, true, (11807/62500)⟩⟩, ⟨.polynomial 25, [42, 6, 85, 36, 39, 92, 31], ⟨235, true, (448693/1000000)⟩⟩]
def state36 : List Endpoint := [⟨235, true, (448693/1000000)⟩, ⟨78, true, (11807/62500)⟩, ⟨345, true, (18077/100000)⟩, ⟨138, true, (270503/1000000)⟩, ⟨279, true, (31249/200000)⟩, ⟨149, true, (173357/1000000)⟩, ⟨359, true, (128621/1000000)⟩, ⟨259, true, (153211/1000000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 26, [62, 93, 83, 37, 96, 28, 70], ⟨17, true, (159051/1000000)⟩⟩, ⟨.polynomial 29, [42, 91, 7, 99, 9, 16, 77], ⟨256, true, (113289/1000000)⟩⟩, ⟨.polynomial 110, [62, 100, 3, 17, 36, 93, 35], ⟨268, true, (157397/1000000)⟩⟩, ⟨.polynomial 111, [85, 14, 8, 96, 87, 30, 56], ⟨145, true, (232789/1000000)⟩⟩, ⟨.polynomial 31, [101, 8, 46, 33, 47, 94, 83], ⟨367, true, (84429/500000)⟩⟩, ⟨.polynomial 32, [102, 30, 99, 34, 39, 95, 84], ⟨368, true, (104727/500000)⟩⟩, ⟨.polynomial 136, [44, 15, 102, 6, 42, 8, 84], ⟨247, true, (180709/1000000)⟩⟩, ⟨.polynomial 137, [25, 93, 64, 47, 49, 13, 61], ⟨57, true, (222529/1000000)⟩⟩]
def state37 : List Endpoint := [⟨57, true, (222529/1000000)⟩, ⟨247, true, (180709/1000000)⟩, ⟨368, true, (104727/500000)⟩, ⟨367, true, (84429/500000)⟩, ⟨145, true, (232789/1000000)⟩, ⟨268, true, (157397/1000000)⟩, ⟨256, true, (113289/1000000)⟩, ⟨17, true, (159051/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 138, [38, 58, 32, 101, 34, 17, 79], ⟨157, true, (194131/1000000)⟩⟩, ⟨.polynomial 117, [44, 90, 98, 8, 43, 92, 56], ⟨48, true, (48411/200000)⟩⟩, ⟨.polynomial 118, [44, 62, 22, 9, 50, 91, 83], ⟨137, true, (199657/1000000)⟩⟩, ⟨.polynomial 40, [17, 53, 19, 6, 51, 68, 89], ⟨679, true, (68173/500000)⟩⟩, ⟨.polynomial 120, [25, 61, 43, 98, 46, 62, 90], ⟨789, true, (143919/1000000)⟩⟩, ⟨.polynomial 121, [111, 29, 103], ⟨29, true, (102371/250000)⟩⟩, ⟨.polynomial 139, [47, 110, 58], ⟨34, false, (20233/25000)⟩⟩, ⟨.polynomial 140, [58, 7, 24], ⟨35, true, (92779/125000)⟩⟩]
def state38 : List Endpoint := [⟨35, true, (92779/125000)⟩, ⟨34, false, (20233/25000)⟩, ⟨29, true, (102371/250000)⟩, ⟨789, true, (143919/1000000)⟩, ⟨679, true, (68173/500000)⟩, ⟨137, true, (199657/1000000)⟩, ⟨48, true, (48411/200000)⟩, ⟨157, true, (194131/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨35, true, (92779/125000)⟩, ⟨34, false, (20233/25000)⟩, ⟨29, true, (102371/250000)⟩, ⟨789, true, (143919/1000000)⟩, ⟨679, true, (68173/500000)⟩, ⟨137, true, (199657/1000000)⟩, ⟨48, true, (48411/200000)⟩, ⟨157, true, (194131/1000000)⟩, ⟨57, true, (222529/1000000)⟩, ⟨247, true, (180709/1000000)⟩, ⟨368, true, (104727/500000)⟩, ⟨367, true, (84429/500000)⟩, ⟨145, true, (232789/1000000)⟩, ⟨268, true, (157397/1000000)⟩, ⟨256, true, (113289/1000000)⟩, ⟨17, true, (159051/1000000)⟩, ⟨345, true, (18077/100000)⟩, ⟨279, true, (31249/200000)⟩, ⟨259, true, (153211/1000000)⟩, ⟨59, true, (29533/250000)⟩, ⟨357, true, (75683/500000)⟩, ⟨237, true, (27613/125000)⟩, ⟨246, true, (37463/200000)⟩, ⟨69, true, (55871/250000)⟩, ⟨16, true, (46761/500000)⟩, ⟨56, true, (8301/40000)⟩, ⟨15, true, (1888/15625)⟩, ⟨568, true, (411483/1000000)⟩, ⟨148, true, (311937/1000000)⟩, ⟨129, true, (190451/500000)⟩, ⟨127, true, (32841/100000)⟩, ⟨37, false, (59169/125000)⟩, ⟨124, true, (35469/50000)⟩, ⟨39, true, (375763/500000)⟩, ⟨67, true, (6787/62500)⟩, ⟨37, true, (368337/1000000)⟩, ⟨578, true, (2386/15625)⟩, ⟨457, true, (76443/500000)⟩, ⟨79, true, (259969/1000000)⟩, ⟨579, true, (1528/15625)⟩, ⟨27, false, (221269/500000)⟩, ⟨179, true, (191543/1000000)⟩, ⟨567, true, (28029/250000)⟩, ⟨189, false, (36802063869/55000000000)⟩, ⟨149, false, (219961273/440000000)⟩, ⟨139, false, (69/100)⟩, ⟨258, false, (378763439841/500000000000)⟩, ⟨124, false, (5443245371/6250000000)⟩, ⟨245, false, (67949375909/100000000000)⟩, ⟨239, false, (334619/500000)⟩, ⟨235, false, (334619/500000)⟩, ⟨58, false, (52937752401/62500000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (181790472973/220000000000)⟩, ⟨38, false, (629311071473/1100000000000)⟩, ⟨35, false, (86671/100000)⟩, ⟨29, false, (3096001193301/5500000000000)⟩, ⟨28, false, (3100700139201/5500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (51072963537/220000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 20, 23, 24, 25, 26, 30, 32, 33, 34, 35, 37, 39, 42, 43, 49, 55, 56, 58, 59, 61, 62, 65, 66, 67, 68, 73, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.polynomial 140, [55, 35, 8], ⟨357, false, (68961/250000)⟩⟩, ⟨.polynomial 141, [75, 25, 65], ⟨13, true, (139761/500000)⟩⟩, ⟨.polynomial 45, [76, 36, 13], ⟨37, true, (7409/20000)⟩⟩, ⟨.polynomial 46, [77, 74, 13], ⟨38, true, (197727/500000)⟩⟩, ⟨.polynomial 142, [78, 57, 27], ⟨369, false, (509837/1000000)⟩⟩, ⟨.polynomial 48, [78, 13, 42], ⟨45, true, (93683/200000)⟩⟩, ⟨.polynomial 49, [79, 21, 66], ⟨14, true, (345051/1000000)⟩⟩, ⟨.polynomial 52, [28, 24, 70], ⟨239, true, (470149/1000000)⟩⟩]
def state39 : List Endpoint := [⟨239, true, (470149/1000000)⟩, ⟨14, true, (345051/1000000)⟩, ⟨45, true, (93683/200000)⟩, ⟨369, false, (509837/1000000)⟩, ⟨38, true, (197727/500000)⟩, ⟨37, true, (7409/20000)⟩, ⟨13, true, (139761/500000)⟩, ⟨357, false, (68961/250000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 143, [28, 13, 15], ⟨135, true, (272577/500000)⟩⟩, ⟨.polynomial 144, [29, 20, 51], ⟨356, true, (21617/50000)⟩⟩, ⟨.polynomial 59, [15, 73, 51], ⟨139, true, (2421/5000)⟩⟩, ⟨.polynomial 60, [22, 74, 15], ⟨369, true, (99551/250000)⟩⟩, ⟨.polynomial 62, [19, 48, 70], ⟨158, true, (87967/200000)⟩⟩, ⟨.polynomial 64, [9, 44], ⟨378, true, (212473/1000000)⟩⟩, ⟨.polynomial 145, [0, 13], ⟨358, true, (155181/1000000)⟩⟩, ⟨.polynomial 125, [27], ⟨134, false, (767211/1000000)⟩⟩]
def state40 : List Endpoint := [⟨134, false, (767211/1000000)⟩, ⟨358, true, (155181/1000000)⟩, ⟨378, true, (212473/1000000)⟩, ⟨158, true, (87967/200000)⟩, ⟨369, true, (99551/250000)⟩, ⟨139, true, (2421/5000)⟩, ⟨356, true, (21617/50000)⟩, ⟨135, true, (272577/500000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 126, [32], ⟨135, false, (81923/100000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 5,9, false⟩, [57, 85, 51, 92, 36, 35, 56], ⟨569, true, (23133/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [75, 31, 89, 93, 11, 50, 46], ⟨146, true, (77349/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [76, 32, 90, 94, 34, 49, 77], ⟨167, true, (75137/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [76, 87, 43, 95, 28, 90, 59], ⟨567, true, (115191/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,8, false⟩, [76, 11, 46, 95, 17, 6], ⟨368, true, (42783/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [77, 12, 47, 96, 28, 88, 84], ⟨468, true, (20919/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,5, true⟩, [78, 43, 31, 20, 78], ⟨357, false, (273731/1000000)⟩⟩]
def state41 : List Endpoint := [⟨357, false, (273731/1000000)⟩, ⟨468, true, (20919/125000)⟩, ⟨368, true, (42783/200000)⟩, ⟨567, true, (115191/1000000)⟩, ⟨167, true, (75137/500000)⟩, ⟨146, true, (77349/200000)⟩, ⟨569, true, (23133/200000)⟩, ⟨135, false, (81923/100000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 0,5, true⟩, [55, 35, 58, 98, 24, 32], ⟨56, true, (53499/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 0,1, true⟩, [56, 36, 59, 99, 23, 40], ⟨16, true, (47687/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,5, true⟩, [57, 37, 60, 100, 81, 2], ⟨356, false, (4411/8000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [81, 5, 98, 101, 53, 18, 14], ⟨156, true, (48333/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 0,5, false⟩, [81, 16, 51, 102, 83, 47], ⟨56, false, (169101/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,5, false⟩, [82, 92, 67, 26, 84, 48], ⟨57, false, (327647/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 2,3, false⟩, [83, 93, 68, 27, 106, 22], ⟨237, true, (5531/25000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 2,9, false⟩, [84, 94, 69, 28, 33, 80], ⟨279, false, (247803/1000000)⟩⟩]
def state42 : List Endpoint := [⟨279, false, (247803/1000000)⟩, ⟨237, true, (5531/25000)⟩, ⟨57, false, (327647/1000000)⟩, ⟨56, false, (169101/500000)⟩, ⟨156, true, (48333/200000)⟩, ⟨356, false, (4411/8000)⟩, ⟨16, true, (47687/500000)⟩, ⟨56, true, (53499/250000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [85, 95, 70, 29, 26, 48, 93], ⟨457, true, (32573/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [85, 0, 41, 106, 104, 10, 60], ⟨678, true, (4997/31250)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [84, 54, 104, 3, 63, 23, 93], ⟨179, true, (212479/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 6,9, true⟩, [85, 55, 105, 4, 102, 23, 17], ⟨679, true, (28581/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [83, 17, 105, 58, 54, 97, 95], ⟨569, true, (119737/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [84, 97, 67, 46, 55, 98, 96], ⟨579, true, (99429/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [21, 45, 43, 58, 104, 100, 66], ⟨478, true, (33363/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,9, true⟩, [12, 18, 50, 59, 72, 58, 62], ⟨79, true, (279379/1000000)⟩⟩]
def state43 : List Endpoint := [⟨79, true, (279379/1000000)⟩, ⟨478, true, (33363/250000)⟩, ⟨579, true, (99429/1000000)⟩, ⟨569, true, (119737/1000000)⟩, ⟨679, true, (28581/200000)⟩, ⟨179, true, (212479/1000000)⟩, ⟨678, true, (4997/31250)⟩, ⟨457, true, (32573/200000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨79, true, (279379/1000000)⟩, ⟨478, true, (33363/250000)⟩, ⟨579, true, (99429/1000000)⟩, ⟨569, true, (119737/1000000)⟩, ⟨679, true, (28581/200000)⟩, ⟨179, true, (212479/1000000)⟩, ⟨678, true, (4997/31250)⟩, ⟨279, false, (247803/1000000)⟩, ⟨57, false, (327647/1000000)⟩, ⟨56, false, (169101/500000)⟩, ⟨156, true, (48333/200000)⟩, ⟨356, false, (4411/8000)⟩, ⟨16, true, (47687/500000)⟩, ⟨56, true, (53499/250000)⟩, ⟨368, true, (42783/200000)⟩, ⟨567, true, (115191/1000000)⟩, ⟨167, true, (75137/500000)⟩, ⟨134, false, (767211/1000000)⟩, ⟨378, true, (212473/1000000)⟩, ⟨369, true, (99551/250000)⟩, ⟨135, true, (272577/500000)⟩, ⟨14, true, (345051/1000000)⟩, ⟨369, false, (509837/1000000)⟩, ⟨38, true, (197727/500000)⟩, ⟨13, true, (139761/500000)⟩, ⟨34, false, (20233/25000)⟩, ⟨29, true, (102371/250000)⟩, ⟨789, true, (143919/1000000)⟩, ⟨137, true, (199657/1000000)⟩, ⟨57, true, (222529/1000000)⟩, ⟨367, true, (84429/500000)⟩, ⟨256, true, (113289/1000000)⟩, ⟨17, true, (159051/1000000)⟩, ⟨345, true, (18077/100000)⟩, ⟨59, true, (29533/250000)⟩, ⟨357, true, (75683/500000)⟩, ⟨69, true, (55871/250000)⟩, ⟨37, false, (59169/125000)⟩, ⟨39, true, (375763/500000)⟩, ⟨189, false, (36802063869/55000000000)⟩, ⟨149, false, (219961273/440000000)⟩, ⟨139, false, (69/100)⟩, ⟨258, false, (378763439841/500000000000)⟩, ⟨245, false, (67949375909/100000000000)⟩, ⟨58, false, (52937752401/62500000000)⟩, ⟨39, false, (181790472973/220000000000)⟩, ⟨35, false, (86671/100000)⟩, ⟨29, false, (3096001193301/5500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (51072963537/220000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 15, 18, 19, 20, 24, 26, 28, 31, 33, 35, 36, 38, 41, 42, 43, 45, 48, 51, 54, 55, 56, 59, 60, 63, 71, 73, 83, 84, 85, 86, 88, 91, 93, 95, 96, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(3,9,6), 7, 3,1, false⟩, [22, 4, 52, 30, 53, 41], ⟨137, false, (353769/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [40, 28, 6, 49, 25, 24, 39], ⟨37, true, (190969/500000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,6, false⟩, [41, 29, 7, 50, 14, 62, 38], ⟨67, true, (55823/500000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 3,6, true⟩, [42, 30, 8, 51, 56, 17, 22], ⟨367, true, (34763/200000)⟩⟩, ⟨.polynomial 68, [1, 8], ⟨39, true, (761401/1000000)⟩⟩, ⟨.polynomial 71, [69, 18, 36], ⟨25, true, (84057/200000)⟩⟩, ⟨.polynomial 72, [70, 3, 63], ⟨27, true, (148823/500000)⟩⟩, ⟨.polynomial 146, [5, 36, 42], ⟨35, true, (755833/1000000)⟩⟩]
def state44 : List Endpoint := [⟨35, true, (755833/1000000)⟩, ⟨27, true, (148823/500000)⟩, ⟨25, true, (84057/200000)⟩, ⟨39, true, (761401/1000000)⟩, ⟨367, true, (34763/200000)⟩, ⟨67, true, (55823/500000)⟩, ⟨37, true, (190969/500000)⟩, ⟨137, false, (353769/1000000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 147, [71, 20, 61], ⟨13, true, (140687/500000)⟩⟩, ⟨.polynomial 148, [46, 72, 6], ⟨367, false, (134353/500000)⟩⟩, ⟨.polynomial 75, [73, 70, 24], ⟨38, true, (79983/200000)⟩⟩, ⟨.polynomial 76, [56, 11, 63], ⟨37, false, (226971/500000)⟩⟩, ⟨.polynomial 76, [57, 10, 64], ⟨79, false, (351383/1000000)⟩⟩, ⟨.polynomial 84, [44, 71, 23], ⟨125, true, (223977/500000)⟩⟩, ⟨.polynomial 86, [72, 71, 30], ⟨127, true, (168137/500000)⟩⟩, ⟨.polynomial 88, [50, 11, 30], ⟨356, true, (110093/250000)⟩⟩]
def state45 : List Endpoint := [⟨356, true, (110093/250000)⟩, ⟨127, true, (168137/500000)⟩, ⟨125, true, (223977/500000)⟩, ⟨79, false, (351383/1000000)⟩, ⟨37, false, (226971/500000)⟩, ⟨38, true, (79983/200000)⟩, ⟨367, false, (134353/500000)⟩, ⟨13, true, (140687/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 89, [44, 68, 21], ⟨139, true, (31571/62500)⟩⟩, ⟨.polynomial 92, [67, 18, 65], ⟨148, true, (79863/250000)⟩⟩, ⟨.polynomial 129, [10, 15, 81, 47, 6], ⟨56, true, (46297/200000)⟩⟩, ⟨.polynomial 130, [10, 16, 82, 51, 7], ⟨16, true, (25447/250000)⟩⟩, ⟨.polynomial 96, [83, 20, 15, 17, 8], ⟨69, true, (244501/1000000)⟩⟩, ⟨.polynomial 5, [13, 76, 10, 54, 46], ⟨358, true, (88089/500000)⟩⟩, ⟨.polynomial 149, [15, 24, 22, 81, 30], ⟨279, true, (21203/125000)⟩⟩, ⟨.polynomial 150, [21, 38, 20, 58, 13], ⟨57, true, (3541/15625)⟩⟩]
def state46 : List Endpoint := [⟨57, true, (3541/15625)⟩, ⟨279, true, (21203/125000)⟩, ⟨358, true, (88089/500000)⟩, ⟨69, true, (244501/1000000)⟩, ⟨16, true, (25447/250000)⟩, ⟨56, true, (46297/200000)⟩, ⟨148, true, (79863/250000)⟩, ⟨139, true, (31571/62500)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 103, [22, 26, 0, 76, 11], ⟨357, true, (33611/200000)⟩⟩, ⟨.polynomial 151, [23, 73, 57, 43, 24], ⟨78, true, (19593/100000)⟩⟩, ⟨.polynomial 152, [0, 78, 26, 44, 14], ⟨789, true, (170907/1000000)⟩⟩, ⟨.polynomial 153, [86, 32, 12, 29, 34], ⟨157, true, (21467/100000)⟩⟩, ⟨.polynomial 154, [3, 34, 46, 43, 18], ⟨578, true, (47773/250000)⟩⟩, ⟨.polynomial 155, [55, 31, 63, 6, 16], ⟨259, true, (34579/200000)⟩⟩, ⟨.polynomial 133, [84, 79, 13, 81, 70], ⟨359, true, (137159/1000000)⟩⟩, ⟨.polynomial 156, [3, 20, 79, 23, 2, 22, 19], ⟨158, true, (462417/1000000)⟩⟩]
def state47 : List Endpoint := [⟨158, true, (462417/1000000)⟩, ⟨359, true, (137159/1000000)⟩, ⟨259, true, (34579/200000)⟩, ⟨578, true, (47773/250000)⟩, ⟨157, true, (21467/100000)⟩, ⟨789, true, (170907/1000000)⟩, ⟨78, true, (19593/100000)⟩, ⟨357, true, (33611/200000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨158, true, (462417/1000000)⟩, ⟨359, true, (137159/1000000)⟩, ⟨259, true, (34579/200000)⟩, ⟨789, true, (170907/1000000)⟩, ⟨357, true, (33611/200000)⟩, ⟨358, true, (88089/500000)⟩, ⟨69, true, (244501/1000000)⟩, ⟨16, true, (25447/250000)⟩, ⟨56, true, (46297/200000)⟩, ⟨148, true, (79863/250000)⟩, ⟨356, true, (110093/250000)⟩, ⟨125, true, (223977/500000)⟩, ⟨79, false, (351383/1000000)⟩, ⟨38, true, (79983/200000)⟩, ⟨25, true, (84057/200000)⟩, ⟨39, true, (761401/1000000)⟩, ⟨67, true, (55823/500000)⟩, ⟨37, true, (190969/500000)⟩, ⟨579, true, (99429/1000000)⟩, ⟨569, true, (119737/1000000)⟩, ⟨179, true, (212479/1000000)⟩, ⟨56, false, (169101/500000)⟩, ⟨356, false, (4411/8000)⟩, ⟨567, true, (115191/1000000)⟩, ⟨134, false, (767211/1000000)⟩, ⟨378, true, (212473/1000000)⟩, ⟨135, true, (272577/500000)⟩, ⟨14, true, (345051/1000000)⟩, ⟨369, false, (509837/1000000)⟩, ⟨17, true, (159051/1000000)⟩, ⟨189, false, (36802063869/55000000000)⟩, ⟨258, false, (378763439841/500000000000)⟩, ⟨245, false, (67949375909/100000000000)⟩, ⟨58, false, (52937752401/62500000000)⟩, ⟨39, false, (181790472973/220000000000)⟩, ⟨35, false, (86671/100000)⟩, ⟨29, false, (3096001193301/5500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 5, 7, 10, 11, 12, 13, 14, 16, 18, 19, 21, 26, 27, 29, 30, 34, 35, 37, 41, 43, 47, 49, 50, 52, 53, 54, 64, 71, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 87, 88, 91, 92, 93, 94, 95, 96] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.polynomial 157, [26, 45, 0, 48, 5, 7, 21], ⟨138, true, (330089/1000000)⟩⟩, ⟨.polynomial 109, [10, 18, 0, 48, 43, 30, 25], ⟨78, true, (54581/250000)⟩⟩, ⟨.polynomial 158, [12, 0, 25, 15, 6, 47, 35], ⟨367, true, (3727/20000)⟩⟩, ⟨.polynomial 25, [20, 5, 43, 17, 18, 47, 15], ⟨235, true, (125171/250000)⟩⟩, ⟨.polynomial 26, [31, 48, 43, 18, 51, 15, 36], ⟨17, true, (83029/500000)⟩⟩, ⟨.polynomial 159, [42, 1, 30, 16, 4, 49, 36], ⟨137, true, (45527/200000)⟩⟩, ⟨.polynomial 137, [14, 46, 29, 21, 22, 7, 34], ⟨57, true, (244289/1000000)⟩⟩, ⟨.polynomial 160, [24, 26, 47, 15, 22, 30, 29], ⟨79, true, (56211/200000)⟩⟩]
def state48 : List Endpoint := [⟨79, true, (56211/200000)⟩, ⟨57, true, (244289/1000000)⟩, ⟨137, true, (45527/200000)⟩, ⟨17, true, (83029/500000)⟩, ⟨235, true, (125171/250000)⟩, ⟨367, true, (3727/20000)⟩, ⟨78, true, (54581/250000)⟩, ⟨138, true, (330089/1000000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 141, [56, 15, 49], ⟨13, true, (71947/250000)⟩⟩, ⟨.polynomial 45, [57, 25, 6], ⟨37, true, (97749/250000)⟩⟩, ⟨.polynomial 47, [44, 2, 50], ⟨37, false, (226133/500000)⟩⟩, ⟨.polynomial 47, [1, 3, 51], ⟨39, true, (765051/1000000)⟩⟩, ⟨.polynomial 144, [16, 9, 35], ⟨356, true, (117399/250000)⟩⟩, ⟨.polynomial 59, [7, 53, 33], ⟨139, true, (266557/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [50, 57, 20, 63, 7, 58, 32], ⟨567, true, (119057/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,5, false⟩, [50, 2, 23, 63, 50], ⟨56, false, (152057/500000)⟩⟩]
def state49 : List Endpoint := [⟨56, false, (152057/500000)⟩, ⟨567, true, (119057/1000000)⟩, ⟨139, true, (266557/500000)⟩, ⟨356, true, (117399/250000)⟩, ⟨39, true, (765051/1000000)⟩, ⟨37, false, (226133/500000)⟩, ⟨37, true, (97749/250000)⟩, ⟨13, true, (71947/250000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨56, false, (152057/500000)⟩, ⟨567, true, (119057/1000000)⟩, ⟨139, true, (266557/500000)⟩, ⟨39, true, (765051/1000000)⟩, ⟨37, false, (226133/500000)⟩, ⟨37, true, (97749/250000)⟩, ⟨13, true, (71947/250000)⟩, ⟨79, true, (56211/200000)⟩, ⟨57, true, (244289/1000000)⟩, ⟨17, true, (83029/500000)⟩, ⟨367, true, (3727/20000)⟩, ⟨789, true, (170907/1000000)⟩, ⟨357, true, (33611/200000)⟩, ⟨67, true, (55823/500000)⟩, ⟨189, false, (36802063869/55000000000)⟩, ⟨35, false, (86671/100000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 4, 5, 6, 7, 8, 9, 11, 13, 19, 20, 32, 46, 51, 53, 54, 61, 62, 64] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 3,5, true⟩, [15, 12, 8, 5, 15], ⟨357, false, (9257/40000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [16, 13, 9, 6, 20, 3, 18], ⟨179, true, (217049/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 0,1, true⟩, [6, 12, 15, 22, 8, 11], ⟨16, true, (105189/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 0,9, true⟩, [7, 13, 16, 23, 6, 10], ⟨69, true, (246653/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,5, true⟩, [8, 14, 17, 24, 19, 3], ⟨356, false, (522121/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 1,9, true⟩, [9, 15, 18, 25, 24, 7, 3], ⟨169, true, (113577/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,6, true⟩, [1, 7, 16, 18, 26, 6], ⟨67, false, (115677/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 1,9, true⟩, [2, 8, 17, 19, 9, 24, 1], ⟨179, true, (236537/1000000)⟩⟩]
def state50 : List Endpoint := [⟨179, true, (236537/1000000)⟩, ⟨67, false, (115677/1000000)⟩, ⟨169, true, (113577/500000)⟩, ⟨356, false, (522121/1000000)⟩, ⟨69, true, (246653/1000000)⟩, ⟨16, true, (105189/1000000)⟩, ⟨179, true, (217049/1000000)⟩, ⟨357, false, (9257/40000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(1,8,9), 7, 0,6, false⟩, [22, 19, 0, 24, 5, 26, 4], ⟨67, true, (117469/1000000)⟩⟩]
def state51 : List Endpoint := [⟨67, true, (117469/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRpppmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9)))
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
  have hkept14 := retain_endpoints hstate13 retainChecked14
  have hstate14 := replayWithCorners_sound hs hx hr hkept14 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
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
  have hkept31 := retain_endpoints hstate30 retainChecked31
  have hstate31 := replayWithCorners_sound hs hx hr hkept31 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hkept36 := retain_endpoints hstate35 retainChecked36
  have hstate36 := replayWithCorners_sound hs hx hr hkept36 checked36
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
  have hkept50 := retain_endpoints hstate49 retainChecked50
  have hstate50 := replayWithCorners_sound hs hx hr hkept50 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  exact false_of_endpoints (index := areaIndex (0,6,7))
    (l := 0) (u := 2) (low := (117469/1000000)) (high := (115677/1000000))
    hstate51 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : False := by
  have hbox := BoundsRpppmm.bounds_hold p hc  hEHQ hACP hAPR hBHP hBPS
  exact Stage0.excluded p hc hbox hEHQ hACP hAPR hBHP hBPS hCFQ hCQS hHQR

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowx.Rpppmmpmm
