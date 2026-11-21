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

/-! The scalar contradiction of the AB/EF route Rpppmmppp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowx.Rpppmmppp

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

def facts : List SFact := [Bracket.fact (0,8,7) true, Bracket.fact (2,5,7) false, Bracket.fact (0,4,7) true, Bracket.fact (7,9,4) false, Bracket.fact (7,9,8) false, Bracket.fact (5,6,2) true, Bracket.fact (4,6,0) false, Bracket.fact (7,8,5) true, Bracket.fact (7,2,8) true, Bracket.fact (7,2,9) false, Bracket.fact (3,6,9) false, Bracket.fact (1,6,8) true, Bracket.fact (7,0,9) false, Bracket.fact (6,8,9) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,5,6) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) true] ++ base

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
    (hHQR : OrientHolds true (Bracket.eval W (1,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) true :: Bracket.fact (1,7,8) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) true hHQR, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb17 := (Bracket.fact (5,6,2) true) :: (Bracket.fact (4,6,0) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (7,2,8) true) :: (Bracket.fact (7,2,9) false) :: (Bracket.fact (3,6,9) false) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (7,0,9) false) :: tb9
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨6, .central true, .hull 2, .hull 4, false, false⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨6, .hull 4, .central false, .hull 3, false, false⟩, ⟨6, .central true, .hull 3, .hull 4, false, false⟩, ⟨3, .hull 6, .central true, .central false, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨0, .hull 4, .central false, .hull 3, false, false⟩, ⟨1, .central false, .hull 4, .hull 5, false, true⟩]) ht9 (by rfl)
  let tb19 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (7,9,8) false) :: tb17
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨3, .central true, .hull 3, .hull 4, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht17 (by rfl)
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
  have hf21 : SFact.Holds W (Bracket.fact (0,8,7) true) := by
    apply Bracket.fact_intro (0,8,7) true
    exact p.entry_cap_outside (k := 0) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb22 := (Bracket.fact (0,8,7) true) :: tb21
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    List.forall_mem_cons.mpr ⟨hf21,ht21⟩
  exact ht22

def seeds : List Endpoint := [⟨389, false, (18900781261/27500000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (1724531037/3437500000)⟩, ⟨135, false, (86671/100000)⟩, ⟨349, false, (40274172883/50000000000)⟩, ⟨134, false, (86908937327/100000000000)⟩, ⟨345, false, (821840859/1562500000)⟩, ⟨289, false, (5743189381/6875000000)⟩, ⟨129, false, (629178210873/1100000000000)⟩, ⟨128, false, (5083934969/6250000000)⟩, ⟨258, false, (378763439841/500000000000)⟩, ⟨125, false, (20645771637/25000000000)⟩, ⟨249, false, (10649824243/12500000000)⟩, ⟨124, false, (5443245371/6250000000)⟩, ⟨245, false, (67949375909/100000000000)⟩, ⟨123, false, (58354542029/100000000000)⟩, ⟨235, false, (334619/500000)⟩, ⟨18, false, (36661/50000)⟩, ⟨14, false, (36661/50000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (181790472973/220000000000)⟩, ⟨38, false, (629311071473/1100000000000)⟩, ⟨13, false, (3177445531/5000000000)⟩, ⟨35, false, (86671/100000)⟩, ⟨34, false, (82442468053/100000000000)⟩, ⟨29, false, (3096001193301/5500000000000)⟩, ⟨28, false, (3100700139201/5500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (510786070349/2200000000000)⟩, ⟨489, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (13047290001/100000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (739975193/1562500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (380011681/800000000)⟩, ⟨345, true, (13329/100000)⟩, ⟨289, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨128, true, (347/500)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (8584151379/25000000000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨89, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (197619237/625000000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hbox : BoundsRpppmm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,8,9) true (18900781261/27500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((18900781261/27500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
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
    cap_seed hs (3,4,5) true (821840859/1562500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((821840859/1562500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (5743189381/6875000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((5743189381/6875000000))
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
    cap_seed hs (0,1,8) false (36661/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((36661/50000))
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
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (510786070349/2200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-510786070349/2200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def terms : SignedPoly := [((-10137/20000),[]), (1,[(1,2,8)]), (1,[(2,6,7)]), (1,[(8,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C0

namespace C1
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (-1,[36, 58]), (1,[38, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,1,6,8,9⟩
def clause : Clause := [[(-1,[126, 289]), (-1,[128, 269]), (1,[129, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [[(-1,[34, 458]), (-1,[45, 348]), (1,[48, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,2,5,1,8⟩
def clause : Clause := [[(1,[245, 148]), (-1,[124, 458]), (-1,[248, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,2,3,1,9⟩
def clause : Clause := [[(-1,[235, 159]), (-1,[125, 359]), (1,[259, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,2,4,7,8⟩
def clause : Clause := [[(-1,[124, 178]), (-1,[127, 148]), (1,[128, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,2,5,8,9⟩
def clause : Clause := [[(1,[125, 189]), (-1,[128, 159]), (-1,[129, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨7,0,2,4,1⟩
def clause : Clause := [[(-1,[27, 147]), (-1,[47, 127]), (1,[17, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨8,2,3,4,1⟩
def clause : Clause := [[(-1,[238, 148]), (1,[248, 138]), (-1,[128, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨8,2,4,5,1⟩
def clause : Clause := [[(-1,[248, 158]), (1,[258, 148]), (-1,[128, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.six 0 4 2 1 7 8
def clause : Clause := [[(-1,[127, 48]), (-1,[178, 24]), (1,[278, 14]), (-1,[128, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.six 0 8 2 1 6 7
def clause : Clause := [[(-1,[126, 78]), (1,[167, 28]), (-1,[267, 18]), (-1,[127, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 0 8 2 1 6 9
def clause : Clause := [[(-1,[126, 89]), (1,[169, 28]), (-1,[269, 18]), (-1,[129, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 2 5 0 3 6 8
def clause : Clause := [[(-1,[36, 258]), (1,[368, 25]), (-1,[68, 235]), (-1,[38, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 2 5 0 4 1 7
def clause : Clause := [[(-1,[14, 257]), (-1,[147, 25]), (1,[17, 245]), (-1,[47, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 2 1 0 3 5 9
def clause : Clause := [[(-1,[35, 129]), (-1,[359, 12]), (-1,[59, 123]), (1,[39, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 2 1 0 6 8 9
def clause : Clause := [[(-1,[68, 129]), (-1,[689, 12]), (-1,[89, 126]), (1,[69, 128])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 2 6 0 3 5 9
def clause : Clause := [[(-1,[35, 269]), (-1,[359, 26]), (-1,[59, 236]), (1,[39, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 3 7 2 1 8 9
def clause : Clause := [[(-1,[128, 379]), (-1,[189, 237]), (1,[289, 137]), (-1,[129, 378])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 3 8 0 4 1 7
def clause : Clause := [[(1,[14, 378]), (-1,[147, 38]), (-1,[17, 348]), (-1,[47, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 1 6 0 3 5 9
def clause : Clause := [[(-1,[35, 169]), (-1,[359, 16]), (-1,[59, 136]), (1,[39, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 1 8 0 2 4 7
def clause : Clause := [[(-1,[24, 178]), (1,[247, 18]), (-1,[47, 128]), (-1,[27, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 1 8 0 2 5 7
def clause : Clause := [[(-1,[25, 178]), (-1,[257, 18]), (1,[57, 128]), (-1,[27, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 1 8 0 3 4 7
def clause : Clause := [[(-1,[34, 178]), (1,[347, 18]), (-1,[47, 138]), (-1,[37, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 1 8 0 3 7 9
def clause : Clause := [[(-1,[37, 189]), (-1,[379, 18]), (1,[79, 138]), (-1,[39, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 1 8 2 4 5 7
def clause : Clause := [[(-1,[245, 178]), (1,[457, 128]), (-1,[257, 148]), (-1,[247, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 6 7 2 3 4 1
def clause : Clause := [[(-1,[234, 167]), (-1,[134, 267]), (1,[124, 367]), (-1,[123, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 6 7 2 4 1 8
def clause : Clause := [[(1,[124, 678]), (-1,[148, 267]), (-1,[128, 467]), (-1,[248, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 6 7 3 4 5 8
def clause : Clause := [[(1,[345, 678]), (-1,[458, 367]), (-1,[358, 467]), (-1,[348, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 6 9 2 3 4 1
def clause : Clause := [[(-1,[234, 169]), (-1,[134, 269]), (1,[124, 369]), (-1,[123, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 7 9 2 3 1 8
def clause : Clause := [[(-1,[123, 789]), (1,[138, 279]), (-1,[128, 379]), (-1,[238, 179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,2,6,9)
def clause : Clause := [[(-1,[26]), (-1,[69]), (1,[29]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (0,1,7,8)
def clause : Clause := [[(-1,[17]), (-1,[78]), (1,[18]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (2,1,6,9)
def clause : Clause := [[(-1,[126]), (-1,[269]), (1,[129]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (2,1,7,8)
def clause : Clause := [[(-1,[127]), (-1,[278]), (1,[128]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (2,7,8,9)
def clause : Clause := [[(-1,[278]), (1,[289]), (-1,[279]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (3,1,7,8)
def clause : Clause := [[(-1,[137]), (-1,[378]), (1,[138]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (3,7,8,9)
def clause : Clause := [[(-1,[378]), (1,[389]), (-1,[379]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (4,5,6,7)
def clause : Clause := [[(1,[456]), (-1,[467]), (-1,[457]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (1,6,7,8)
def clause : Clause := [[(-1,[167]), (-1,[178]), (1,[168]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C64

namespace C65
def rel : Relation := Relation.supportPent (1,9,5,7,2) false
def clause : Clause := [(rel.index facts true).getD []]
end C65

namespace C66
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C66

namespace C67
def terms : SignedPoly := earSupportTerms (0,5,4,8,3) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C67

namespace C68
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,5,0)]), (-1,[(5,6,7)]), (-1,[(0,6,7)])]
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
def rel : Relation := Relation.fan (0,2,8) 6
def clause : Clause := [[(1,[28]), (-1,[26]), (-1,[268]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.fan (0,1,8) 7
def clause : Clause := [[(1,[18]), (-1,[17]), (-1,[178]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.fan (0,8,9) 7
def clause : Clause := [[(1,[89]), (-1,[78]), (-1,[789]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.fan (2,1,8) 7
def clause : Clause := [[(1,[128]), (-1,[127]), (-1,[178]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.fan (2,8,9) 7
def clause : Clause := [[(1,[289]), (-1,[278]), (-1,[789]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.fan (3,1,8) 7
def clause : Clause := [[(1,[138]), (-1,[137]), (-1,[178]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [[(1,[456]), (-1,[457]), (-1,[567]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨0,3,1,6,8⟩
def clause : Clause := [[(-1,[13, 68]), (-1,[36, 18]), (1,[38, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨2,3,1,8,9⟩
def clause : Clause := [[(-1,[123, 289]), (-1,[238, 129]), (1,[239, 128])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨2,4,1,6,9⟩
def clause : Clause := [[(-1,[124, 269]), (1,[246, 129]), (-1,[249, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.plucker ⟨2,1,6,7,8⟩
def clause : Clause := [[(-1,[126, 278]), (1,[127, 268]), (-1,[128, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.plucker ⟨4,2,5,1,9⟩
def clause : Clause := [[(-1,[245, 149]), (-1,[124, 459]), (1,[249, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.plucker ⟨4,2,1,6,7⟩
def clause : Clause := [[(-1,[124, 467]), (-1,[246, 147]), (1,[247, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.plucker ⟨5,0,3,6,7⟩
def clause : Clause := [[(-1,[35, 567]), (-1,[56, 357]), (1,[57, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.plucker ⟨1,2,5,7,8⟩
def clause : Clause := [[(-1,[125, 178]), (-1,[127, 158]), (1,[128, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.plucker ⟨7,0,2,1,8⟩
def clause : Clause := [[(-1,[27, 178]), (1,[17, 278]), (-1,[78, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.plucker ⟨8,0,2,1,7⟩
def clause : Clause := [[(-1,[28, 178]), (1,[18, 278]), (-1,[78, 128])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.six 0 5 2 4 1 8
def clause : Clause := [[(1,[124, 58]), (-1,[148, 25]), (-1,[128, 45]), (-1,[248, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.six 0 7 3 4 5 8
def clause : Clause := [[(1,[345, 78]), (-1,[458, 37]), (-1,[358, 47]), (-1,[348, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.six 0 8 2 5 1 6
def clause : Clause := [[(-1,[125, 68]), (1,[156, 28]), (-1,[126, 58]), (-1,[256, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.six 2 1 0 4 6 9
def clause : Clause := [[(-1,[46, 129]), (-1,[469, 12]), (1,[69, 124]), (-1,[49, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.six 2 7 4 5 1 9
def clause : Clause := [[(1,[145, 279]), (-1,[159, 247]), (-1,[149, 257]), (-1,[459, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.six 2 9 0 3 6 8
def clause : Clause := [[(-1,[36, 289]), (1,[368, 29]), (-1,[68, 239]), (-1,[38, 269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.six 3 7 0 5 1 9
def clause : Clause := [[(-1,[15, 379]), (-1,[159, 37]), (-1,[19, 357]), (1,[59, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.six 4 6 2 1 7 8
def clause : Clause := [[(-1,[127, 468]), (-1,[178, 246]), (1,[278, 146]), (-1,[128, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.six 4 6 5 1 7 8
def clause : Clause := [[(-1,[157, 468]), (-1,[178, 456]), (1,[578, 146]), (-1,[158, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.six 5 7 2 1 8 9
def clause : Clause := [[(-1,[128, 579]), (-1,[189, 257]), (1,[289, 157]), (-1,[129, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.six 1 7 3 4 5 8
def clause : Clause := [[(-1,[345, 178]), (-1,[458, 137]), (1,[358, 147]), (-1,[348, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.six 1 8 2 4 6 7
def clause : Clause := [[(-1,[246, 178]), (-1,[467, 128]), (-1,[267, 148]), (1,[247, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.six 7 8 2 4 5 1
def clause : Clause := [[(-1,[245, 178]), (-1,[145, 278]), (-1,[125, 478]), (1,[124, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.six 7 8 4 1 6 9
def clause : Clause := [[(1,[146, 789]), (-1,[169, 478]), (-1,[469, 178]), (-1,[149, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.supportPent (4,7,0,6,8) true
def clause : Clause := [(rel.index facts true).getD []]
end C119

namespace C120
def rel : Relation := Relation.supportPent (8,6,0,7,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C120

namespace C121
def rel : Relation := Relation.supportPent (4,5,9,1,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C121

namespace C122
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C122

namespace C123
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.fan (5,6,8) 7
def clause : Clause := [[(1,[568]), (-1,[567]), (-1,[678]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.plucker ⟨2,3,1,6,7⟩
def clause : Clause := [[(-1,[123, 267]), (1,[236, 127]), (-1,[237, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.plucker ⟨2,4,1,6,7⟩
def clause : Clause := [[(-1,[124, 267]), (1,[246, 127]), (-1,[247, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.plucker ⟨7,0,2,4,8⟩
def clause : Clause := [[(-1,[27, 478]), (-1,[47, 278]), (1,[78, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.plucker ⟨7,2,4,1,8⟩
def clause : Clause := [[(-1,[247, 178]), (-1,[127, 478]), (1,[278, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.plucker ⟨7,2,5,1,9⟩
def clause : Clause := [[(-1,[257, 179]), (-1,[127, 579]), (1,[279, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.plucker ⟨7,4,1,6,9⟩
def clause : Clause := [[(-1,[147, 679]), (-1,[467, 179]), (1,[479, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.plucker ⟨8,0,2,4,7⟩
def clause : Clause := [[(-1,[28, 478]), (1,[48, 278]), (-1,[78, 248])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C132

namespace C133
def rel : Relation := Relation.plucker ⟨8,3,4,5,6⟩
def clause : Clause := [[(-1,[348, 568]), (1,[358, 468]), (-1,[368, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C133

namespace C134
def rel : Relation := Relation.six 0 6 2 1 7 9
def clause : Clause := [[(1,[127, 69]), (-1,[179, 26]), (-1,[279, 16]), (-1,[129, 67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C134

namespace C135
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (-1,[257, 14]), (1,[57, 124]), (-1,[27, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C135

namespace C136
def rel : Relation := Relation.six 4 6 1 7 8 9
def clause : Clause := [[(-1,[178, 469]), (1,[789, 146]), (-1,[189, 467]), (-1,[179, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C136

namespace C137
def rel : Relation := Relation.six 4 7 0 3 1 8
def clause : Clause := [[(-1,[13, 478]), (-1,[138, 47]), (1,[18, 347]), (-1,[38, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C137

namespace C138
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C138

namespace C139
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C139

namespace C140
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C140

namespace C141
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [[(-1,[567]), (-1,[578]), (1,[568]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C141

namespace C142
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C142

namespace C143
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C143

namespace C144
def rel : Relation := Relation.plucker ⟨1,2,4,5,8⟩
def clause : Clause := [[(1,[124, 158]), (-1,[125, 148]), (-1,[128, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C144

namespace C145
def rel : Relation := Relation.plucker ⟨6,2,4,7,8⟩
def clause : Clause := [[(1,[246, 678]), (-1,[267, 468]), (-1,[268, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C145

namespace C146
def rel : Relation := Relation.plucker ⟨7,2,3,1,9⟩
def clause : Clause := [[(-1,[237, 179]), (-1,[127, 379]), (1,[279, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C146

namespace C147
def rel : Relation := Relation.plucker ⟨7,2,4,1,6⟩
def clause : Clause := [[(1,[247, 167]), (-1,[127, 467]), (-1,[267, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C147

namespace C148
def rel : Relation := Relation.plucker ⟨8,2,4,6,7⟩
def clause : Clause := [[(-1,[248, 678]), (-1,[268, 478]), (1,[278, 468])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C148

namespace C149
def rel : Relation := Relation.plucker ⟨8,3,4,5,1⟩
def clause : Clause := [[(-1,[348, 158]), (1,[358, 148]), (-1,[138, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C149

namespace C150
def rel : Relation := Relation.six 2 6 3 1 7 9
def clause : Clause := [[(-1,[137, 269]), (-1,[179, 236]), (-1,[379, 126]), (1,[139, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C150

namespace C151
def rel : Relation := Relation.six 2 7 3 5 1 9
def clause : Clause := [[(1,[135, 279]), (-1,[159, 237]), (-1,[139, 257]), (-1,[359, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C151

namespace C152
def rel : Relation := Relation.six 2 8 4 1 6 7
def clause : Clause := [[(1,[146, 278]), (-1,[167, 248]), (-1,[467, 128]), (-1,[147, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C152

namespace C153
def rel : Relation := Relation.six 2 9 4 1 6 7
def clause : Clause := [[(-1,[146, 279]), (1,[167, 249]), (-1,[467, 129]), (-1,[147, 269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C153

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause, C137.clause, C138.clause, C139.clause, C140.clause, C141.clause, C142.clause, C143.clause, C144.clause, C145.clause, C146.clause, C147.clause, C148.clause, C149.clause, C150.clause, C151.clause, C152.clause, C153.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨signed_clause hs C0.terms (by
      have hS := p.triangle_spread (i := 7) (j := 1) (k := 3) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 1) (b := 2) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 2) (c := 8) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 2)|+|sarea (W 6) (W 7) (W 8)| ≤ sarea (W 1) (W 2) (W 8) at hS
      have hb : sarea (W 6) (W 7) (W 2) < 0 := Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C0.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 2) (W 6) (W 7),sarea_cycle (W 8) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,9,5,7,2) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C66.terms (by
      have h := p.upper_area.2
      norm_num [C66.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 0 5 4 8 3 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C68.terms (by
      have hS := p.triangle_spread (i := 2) (j := 5) (k := 0) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 5) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 5) (c := 0) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 5)|+|sarea (W 6) (W 7) (W 0)| ≤ sarea (W 3) (W 5) (W 0) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 5) := Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 0) := Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C68.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 5) (W 6) (W 7),sarea_cycle (W 0) (W 6) (W 7)] at hS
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
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel false (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel false (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel false (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel false (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel false (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel false (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel false (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel true (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,7,0,6,8) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,6,0,7,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,5,9,1,6) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C122.terms (by
      have h := p.upper_area.1
      norm_num [C122.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel false (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel false (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel true (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel true (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel true (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel true (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel true (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel false (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel true (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel false (by decide) (by decide +kernel)),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel true (by decide) (by decide +kernel)),
    (by rw [← C134.index_eq]; exact equation_clause hs C134.rel false (by decide) (by decide +kernel)),
    (by rw [← C135.index_eq]; exact equation_clause hs C135.rel false (by decide) (by decide +kernel)),
    (by rw [← C136.index_eq]; exact equation_clause hs C136.rel true (by decide) (by decide +kernel)),
    (by rw [← C137.index_eq]; exact equation_clause hs C137.rel false (by decide) (by decide +kernel)),
    (by rw [← C138.index_eq]; exact equation_clause hs C138.rel true (by decide) (by decide +kernel)),
    (by rw [← C139.index_eq]; exact equation_clause hs C139.rel true (by decide) (by decide +kernel)),
    (by rw [← C140.index_eq]; exact equation_clause hs C140.rel true (by decide) (by decide +kernel)),
    (by rw [← C141.index_eq]; exact equation_clause hs C141.rel false (by decide) (by decide +kernel)),
    (by rw [← C142.index_eq]; exact equation_clause hs C142.rel true (by decide) (by decide +kernel)),
    (by rw [← C143.index_eq]; exact equation_clause hs C143.rel true (by decide) (by decide +kernel)),
    (by rw [← C144.index_eq]; exact equation_clause hs C144.rel false (by decide) (by decide +kernel)),
    (by rw [← C145.index_eq]; exact equation_clause hs C145.rel false (by decide) (by decide +kernel)),
    (by rw [← C146.index_eq]; exact equation_clause hs C146.rel true (by decide) (by decide +kernel)),
    (by rw [← C147.index_eq]; exact equation_clause hs C147.rel true (by decide) (by decide +kernel)),
    (by rw [← C148.index_eq]; exact equation_clause hs C148.rel false (by decide) (by decide +kernel)),
    (by rw [← C149.index_eq]; exact equation_clause hs C149.rel true (by decide) (by decide +kernel)),
    (by rw [← C150.index_eq]; exact equation_clause hs C150.rel false (by decide) (by decide +kernel)),
    (by rw [← C151.index_eq]; exact equation_clause hs C151.rel true (by decide) (by decide +kernel)),
    (by rw [← C152.index_eq]; exact equation_clause hs C152.rel true (by decide) (by decide +kernel)),
    (by rw [← C153.index_eq]; exact equation_clause hs C153.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [9, 59], ⟨678, false, (10679/50000)⟩⟩, ⟨.polynomial 1, [15, 66, 46], ⟨247, false, (246747/500000)⟩⟩, ⟨.polynomial 2, [91, 79, 90, 82, 22], ⟨15, true, (27377/250000)⟩⟩, ⟨.polynomial 3, [92, 78, 90, 84, 24], ⟨56, true, (158169/1000000)⟩⟩, ⟨.polynomial 4, [76, 71, 74, 72, 13], ⟨234, true, (111243/1000000)⟩⟩, ⟨.polynomial 5, [68, 62, 66, 63, 13], ⟨268, true, (158203/1000000)⟩⟩, ⟨.polynomial 6, [95, 60, 91, 62, 30], ⟨358, true, (24679/200000)⟩⟩, ⟨.polynomial 7, [97, 51, 91, 61, 13], ⟨48, true, (105237/1000000)⟩⟩]
def state0 : List Endpoint := [⟨48, true, (105237/1000000)⟩, ⟨358, true, (24679/200000)⟩, ⟨268, true, (158203/1000000)⟩, ⟨234, true, (111243/1000000)⟩, ⟨56, true, (158169/1000000)⟩, ⟨15, true, (27377/250000)⟩, ⟨247, false, (246747/500000)⟩, ⟨678, false, (10679/50000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [76, 52, 75, 54, 22], ⟨148, true, (56421/500000)⟩⟩, ⟨.polynomial 9, [98, 45, 6, 60, 12], ⟨59, true, (109719/1000000)⟩⟩, ⟨.polynomial 10, [83, 46, 76, 61, 13], ⟨259, true, (140469/1000000)⟩⟩, ⟨.polynomial 11, [79, 47, 71, 57, 22], ⟨149, true, (122233/1000000)⟩⟩, ⟨.polynomial 12, [80, 43, 74, 3, 21], ⟨147, true, (118049/1000000)⟩⟩, ⟨.polynomial 13, [74, 49, 73, 50, 24], ⟨189, true, (9787/62500)⟩⟩, ⟨.polynomial 14, [105, 1, 96, 76, 12], ⟨17, true, (119317/1000000)⟩⟩, ⟨.polynomial 15, [85, 6, 76, 69, 16], ⟨248, true, (27187/250000)⟩⟩]
def state1 : List Endpoint := [⟨248, true, (27187/250000)⟩, ⟨17, true, (119317/1000000)⟩, ⟨189, true, (9787/62500)⟩, ⟨147, true, (118049/1000000)⟩, ⟨149, true, (122233/1000000)⟩, ⟨259, true, (140469/1000000)⟩, ⟨59, true, (109719/1000000)⟩, ⟨148, true, (56421/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [0, 53, 77, 60, 26], ⟨148, true, (118531/1000000)⟩⟩, ⟨.polynomial 17, [51, 113, 75, 106, 6, 104, 37], ⟨256, true, (104383/1000000)⟩⟩, ⟨.polynomial 18, [91, 100, 70, 113, 83, 108, 37], ⟨237, true, (4713/40000)⟩⟩, ⟨.polynomial 19, [81, 11, 50, 114, 80, 101, 37], ⟨278, true, (163457/1000000)⟩⟩, ⟨.polynomial 20, [88, 95, 3, 112, 4, 99, 29], ⟨46, true, (10533/100000)⟩⟩, ⟨.polynomial 21, [4, 112, 82, 103, 5, 6, 34], ⟨78, true, (63489/500000)⟩⟩, ⟨.polynomial 22, [85, 0, 81, 100, 84, 97, 48], ⟨167, true, (22599/200000)⟩⟩, ⟨.polynomial 23, [86, 97, 81, 101, 83, 98, 49], ⟨169, true, (138073/1000000)⟩⟩]
def state2 : List Endpoint := [⟨169, true, (138073/1000000)⟩, ⟨167, true, (22599/200000)⟩, ⟨78, true, (63489/500000)⟩, ⟨46, true, (10533/100000)⟩, ⟨278, true, (163457/1000000)⟩, ⟨237, true, (4713/40000)⟩, ⟨256, true, (104383/1000000)⟩, ⟨148, true, (118531/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [111, 88, 99, 97, 109, 6, 51], ⟨368, true, (23483/200000)⟩⟩, ⟨.polynomial 25, [108, 90, 12, 119, 107, 91, 39], ⟨17, true, (33413/250000)⟩⟩, ⟨.polynomial 26, [115, 86, 77, 119, 16, 98, 37], ⟨39, true, (75737/250000)⟩⟩, ⟨.polynomial 27, [102, 87, 56, 120, 101, 90, 36], ⟨69, true, (47847/500000)⟩⟩, ⟨.polynomial 28, [117, 86, 79, 120, 18, 99, 48], ⟨256, true, (1904/15625)⟩⟩, ⟨.polynomial 29, [90, 76, 15, 10, 89, 77, 36], ⟨137, true, (16301/125000)⟩⟩, ⟨.polynomial 30, [17, 115, 4, 84, 112, 79, 48], ⟨378, true, (97259/1000000)⟩⟩, ⟨.polynomial 31, [120, 7, 82, 110, 21, 81, 51], ⟨156, true, (4991/31250)⟩⟩]
def state3 : List Endpoint := [⟨156, true, (4991/31250)⟩, ⟨378, true, (97259/1000000)⟩, ⟨137, true, (16301/125000)⟩, ⟨256, true, (1904/15625)⟩, ⟨69, true, (47847/500000)⟩, ⟨39, true, (75737/250000)⟩, ⟨17, true, (33413/250000)⟩, ⟨368, true, (23483/200000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [127, 63, 114, 93, 123, 15, 49], ⟨247, true, (33703/200000)⟩⟩, ⟨.polynomial 33, [127, 64, 98, 111, 124, 70, 42], ⟨57, true, (14343/100000)⟩⟩, ⟨.polynomial 34, [124, 65, 116, 83, 120, 17, 51], ⟨347, true, (24119/200000)⟩⟩, ⟨.polynomial 35, [121, 21, 82, 113, 8, 66, 36], ⟨79, true, (70877/500000)⟩⟩, ⟨.polynomial 36, [105, 67, 101, 19, 3, 73, 45], ⟨457, true, (23387/250000)⟩⟩, ⟨.polynomial 37, [32, 14, 92, 96, 109, 79, 50], ⟨367, true, (94949/1000000)⟩⟩, ⟨.polynomial 38, [21, 97, 99, 80, 22, 15, 51], ⟨678, true, (50437/500000)⟩⟩, ⟨.polynomial 39, [83, 1, 32, 81, 93, 74, 38], ⟨345, true, (135569/1000000)⟩⟩]
def state4 : List Endpoint := [⟨345, true, (135569/1000000)⟩, ⟨678, true, (50437/500000)⟩, ⟨367, true, (94949/1000000)⟩, ⟨457, true, (23387/250000)⟩, ⟨79, true, (70877/500000)⟩, ⟨347, true, (24119/200000)⟩, ⟨57, true, (14343/100000)⟩, ⟨247, true, (33703/200000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨345, true, (135569/1000000)⟩, ⟨678, true, (50437/500000)⟩, ⟨367, true, (94949/1000000)⟩, ⟨457, true, (23387/250000)⟩, ⟨79, true, (70877/500000)⟩, ⟨347, true, (24119/200000)⟩, ⟨57, true, (14343/100000)⟩, ⟨247, true, (33703/200000)⟩, ⟨156, true, (4991/31250)⟩, ⟨378, true, (97259/1000000)⟩, ⟨137, true, (16301/125000)⟩, ⟨256, true, (1904/15625)⟩, ⟨69, true, (47847/500000)⟩, ⟨17, true, (33413/250000)⟩, ⟨368, true, (23483/200000)⟩, ⟨169, true, (138073/1000000)⟩, ⟨167, true, (22599/200000)⟩, ⟨78, true, (63489/500000)⟩, ⟨46, true, (10533/100000)⟩, ⟨278, true, (163457/1000000)⟩, ⟨237, true, (4713/40000)⟩, ⟨148, true, (118531/1000000)⟩, ⟨248, true, (27187/250000)⟩, ⟨189, true, (9787/62500)⟩, ⟨147, true, (118049/1000000)⟩, ⟨149, true, (122233/1000000)⟩, ⟨259, true, (140469/1000000)⟩, ⟨59, true, (109719/1000000)⟩, ⟨48, true, (105237/1000000)⟩, ⟨358, true, (24679/200000)⟩, ⟨268, true, (158203/1000000)⟩, ⟨234, true, (111243/1000000)⟩, ⟨56, true, (158169/1000000)⟩, ⟨389, false, (18900781261/27500000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (1724531037/3437500000)⟩, ⟨349, false, (40274172883/50000000000)⟩, ⟨134, false, (86908937327/100000000000)⟩, ⟨345, false, (821840859/1562500000)⟩, ⟨289, false, (5743189381/6875000000)⟩, ⟨129, false, (629178210873/1100000000000)⟩, ⟨128, false, (5083934969/6250000000)⟩, ⟨258, false, (378763439841/500000000000)⟩, ⟨125, false, (20645771637/25000000000)⟩, ⟨249, false, (10649824243/12500000000)⟩, ⟨124, false, (5443245371/6250000000)⟩, ⟨245, false, (67949375909/100000000000)⟩, ⟨123, false, (58354542029/100000000000)⟩, ⟨235, false, (334619/500000)⟩, ⟨18, false, (36661/50000)⟩, ⟨14, false, (36661/50000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (181790472973/220000000000)⟩, ⟨38, false, (629311071473/1100000000000)⟩, ⟨13, false, (3177445531/5000000000)⟩, ⟨35, false, (86671/100000)⟩, ⟨34, false, (82442468053/100000000000)⟩, ⟨29, false, (3096001193301/5500000000000)⟩, ⟨28, false, (3100700139201/5500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (510786070349/2200000000000)⟩, ⟨489, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (13047290001/100000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (739975193/1562500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (380011681/800000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨128, true, (347/500)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 26, 27, 28, 29, 30, 32, 33, 34, 35, 36, 40, 41, 42, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 90, 91, 92, 93, 94, 95, 98, 99, 101, 103, 105, 108, 110, 111, 112, 115, 116, 117, 122, 127, 128, 129, 132, 133, 136] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [31, 15, 82, 83, 91, 71, 45], ⟨369, true, (157737/1000000)⟩⟩, ⟨.polynomial 41, [92, 61, 86, 77, 90, 62, 35], ⟨279, true, (71839/500000)⟩⟩, ⟨.polynomial 42, [101, 94, 32], ⟨28, true, (344203/1000000)⟩⟩, ⟨.polynomial 43, [102, 15, 86], ⟨29, true, (140847/500000)⟩⟩, ⟨.polynomial 44, [100, 97, 6], ⟨37, true, (280949/1000000)⟩⟩, ⟨.polynomial 45, [101, 97, 19], ⟨38, true, (60683/200000)⟩⟩, ⟨.polynomial 46, [102, 18, 5], ⟨39, true, (346431/1000000)⟩⟩, ⟨.polynomial 47, [102, 13, 10], ⟨45, true, (164989/500000)⟩⟩]
def state5 : List Endpoint := [⟨45, true, (164989/500000)⟩, ⟨39, true, (346431/1000000)⟩, ⟨38, true, (60683/200000)⟩, ⟨37, true, (280949/1000000)⟩, ⟨29, true, (140847/500000)⟩, ⟨28, true, (344203/1000000)⟩, ⟨279, true, (71839/500000)⟩, ⟨369, true, (157737/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [103, 21, 32], ⟨14, true, (344701/1000000)⟩⟩, ⟨.polynomial 49, [104, 13, 78], ⟨49, true, (163877/500000)⟩⟩, ⟨.polynomial 50, [16, 27, 74], ⟨58, true, (22713/62500)⟩⟩, ⟨.polynomial 51, [24, 28, 73], ⟨18, true, (35363/100000)⟩⟩, ⟨.polynomial 52, [29, 16, 72], ⟨89, true, (90433/250000)⟩⟩, ⟨.polynomial 53, [20, 11, 82], ⟨249, true, (405193/1000000)⟩⟩, ⟨.polynomial 54, [25, 100, 22], ⟨125, true, (46821/125000)⟩⟩, ⟨.polynomial 55, [101, 99, 31], ⟨127, true, (59799/200000)⟩⟩]
def state6 : List Endpoint := [⟨127, true, (59799/200000)⟩, ⟨125, true, (46821/125000)⟩, ⟨249, true, (405193/1000000)⟩, ⟨89, true, (90433/250000)⟩, ⟨18, true, (35363/100000)⟩, ⟨58, true, (22713/62500)⟩, ⟨49, true, (163877/500000)⟩, ⟨14, true, (344701/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 56, [102, 99, 31], ⟨129, true, (324073/1000000)⟩⟩, ⟨.polynomial 57, [58, 36, 79], ⟨127, false, (556973/1000000)⟩⟩, ⟨.polynomial 58, [37, 16, 78], ⟨289, true, (80027/200000)⟩⟩, ⟨.polynomial 59, [24, 95, 88], ⟨349, true, (61319/200000)⟩⟩, ⟨.polynomial 60, [30, 29, 82], ⟨138, true, (320667/1000000)⟩⟩, ⟨.polynomial 61, [30, 97, 81], ⟨389, true, (283259/1000000)⟩⟩, ⟨.polynomial 62, [25, 94, 87], ⟨456, true, (69887/250000)⟩⟩, ⟨.polynomial 63, [39, 85, 24], ⟨168, true, (306869/1000000)⟩⟩]
def state7 : List Endpoint := [⟨168, true, (306869/1000000)⟩, ⟨456, true, (69887/250000)⟩, ⟨389, true, (283259/1000000)⟩, ⟨138, true, (320667/1000000)⟩, ⟨349, true, (61319/200000)⟩, ⟨289, true, (80027/200000)⟩, ⟨127, false, (556973/1000000)⟩, ⟨129, true, (324073/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 64, [15, 75], ⟨15, true, (28051/250000)⟩⟩, ⟨.polynomial 65, [8, 7], ⟨179, true, (147631/1000000)⟩⟩, ⟨.polynomial 66, [26], ⟨135, false, (864431/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 4,8, true⟩, [86, 38, 59, 126, 55, 49, 101], ⟨468, true, (98771/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [87, 39, 60, 127, 122, 11, 94], ⟨169, true, (9123/62500)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 0,9, true⟩, [87, 59, 121, 128, 25, 16], ⟨69, true, (106141/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [88, 60, 122, 129, 125, 37, 100], ⟨467, true, (105457/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [88, 114, 1, 130, 26, 51, 107], ⟨367, true, (32183/250000)⟩⟩]
def state8 : List Endpoint := [⟨367, true, (32183/250000)⟩, ⟨467, true, (105457/1000000)⟩, ⟨69, true, (106141/1000000)⟩, ⟨169, true, (9123/62500)⟩, ⟨468, true, (98771/1000000)⟩, ⟨135, false, (864431/1000000)⟩, ⟨179, true, (147631/1000000)⟩, ⟨15, true, (28051/250000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 3,8, false⟩, [89, 115, 2, 131, 26, 121, 10], ⟨368, true, (39799/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [90, 116, 3, 132, 39, 120, 96], ⟨567, true, (101331/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [87, 1, 126, 130, 132, 23], ⟨56, true, (17189/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,1, true⟩, [88, 2, 127, 131, 132, 23], ⟨16, true, (102839/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,9, true⟩, [89, 3, 128, 132, 29, 23], ⟨69, true, (57559/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [90, 4, 129, 133, 92, 66], ⟨356, false, (564869/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [91, 5, 130, 134, 13, 118, 105], ⟨156, true, (190451/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,8, false⟩, [89, 63, 52, 134, 36, 61, 124], ⟨278, true, (27611/125000)⟩⟩]
def state9 : List Endpoint := [⟨278, true, (27611/125000)⟩, ⟨156, true, (190451/1000000)⟩, ⟨356, false, (564869/1000000)⟩, ⟨69, true, (57559/500000)⟩, ⟨16, true, (102839/1000000)⟩, ⟨56, true, (17189/100000)⟩, ⟨567, true, (101331/1000000)⟩, ⟨368, true, (39799/250000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨278, true, (27611/125000)⟩, ⟨156, true, (190451/1000000)⟩, ⟨356, false, (564869/1000000)⟩, ⟨69, true, (57559/500000)⟩, ⟨16, true, (102839/1000000)⟩, ⟨56, true, (17189/100000)⟩, ⟨567, true, (101331/1000000)⟩, ⟨367, true, (32183/250000)⟩, ⟨467, true, (105457/1000000)⟩, ⟨169, true, (9123/62500)⟩, ⟨468, true, (98771/1000000)⟩, ⟨135, false, (864431/1000000)⟩, ⟨179, true, (147631/1000000)⟩, ⟨168, true, (306869/1000000)⟩, ⟨456, true, (69887/250000)⟩, ⟨389, true, (283259/1000000)⟩, ⟨138, true, (320667/1000000)⟩, ⟨349, true, (61319/200000)⟩, ⟨289, true, (80027/200000)⟩, ⟨127, false, (556973/1000000)⟩, ⟨129, true, (324073/1000000)⟩, ⟨127, true, (59799/200000)⟩, ⟨125, true, (46821/125000)⟩, ⟨249, true, (405193/1000000)⟩, ⟨49, true, (163877/500000)⟩, ⟨14, true, (344701/1000000)⟩, ⟨45, true, (164989/500000)⟩, ⟨38, true, (60683/200000)⟩, ⟨29, true, (140847/500000)⟩, ⟨279, true, (71839/500000)⟩, ⟨369, true, (157737/1000000)⟩, ⟨345, true, (135569/1000000)⟩, ⟨347, true, (24119/200000)⟩, ⟨247, true, (33703/200000)⟩, ⟨137, true, (16301/125000)⟩, ⟨256, true, (1904/15625)⟩, ⟨17, true, (33413/250000)⟩, ⟨167, true, (22599/200000)⟩, ⟨78, true, (63489/500000)⟩, ⟨46, true, (10533/100000)⟩, ⟨148, true, (118531/1000000)⟩, ⟨248, true, (27187/250000)⟩, ⟨189, true, (9787/62500)⟩, ⟨147, true, (118049/1000000)⟩, ⟨149, true, (122233/1000000)⟩, ⟨259, true, (140469/1000000)⟩, ⟨59, true, (109719/1000000)⟩, ⟨234, true, (111243/1000000)⟩, ⟨389, false, (18900781261/27500000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (1724531037/3437500000)⟩, ⟨349, false, (40274172883/50000000000)⟩, ⟨134, false, (86908937327/100000000000)⟩, ⟨345, false, (821840859/1562500000)⟩, ⟨289, false, (5743189381/6875000000)⟩, ⟨129, false, (629178210873/1100000000000)⟩, ⟨128, false, (5083934969/6250000000)⟩, ⟨258, false, (378763439841/500000000000)⟩, ⟨125, false, (20645771637/25000000000)⟩, ⟨249, false, (10649824243/12500000000)⟩, ⟨124, false, (5443245371/6250000000)⟩, ⟨245, false, (67949375909/100000000000)⟩, ⟨123, false, (58354542029/100000000000)⟩, ⟨235, false, (334619/500000)⟩, ⟨18, false, (36661/50000)⟩, ⟨14, false, (36661/50000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (181790472973/220000000000)⟩, ⟨38, false, (629311071473/1100000000000)⟩, ⟨13, false, (3177445531/5000000000)⟩, ⟨35, false, (86671/100000)⟩, ⟨34, false, (82442468053/100000000000)⟩, ⟨29, false, (3096001193301/5500000000000)⟩, ⟨28, false, (3100700139201/5500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (510786070349/2200000000000)⟩, ⟨489, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (13047290001/100000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (380011681/800000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨128, true, (347/500)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 30, 31, 32, 34, 36, 38, 39, 40, 45, 47, 50, 51, 53, 56, 57, 58, 61, 62, 63, 64, 65, 66, 67, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 102, 106, 107, 108, 111, 113, 114, 115, 116, 117, 118, 119, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [65, 43, 36, 101, 27, 87, 16], ⟨378, true, (155753/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 6,8, false⟩, [66, 44, 37, 102, 99, 11, 14], ⟨678, true, (60589/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 7, 2,3, false⟩, [66, 77, 40, 38, 109, 99, 97], ⟨237, true, (125211/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 7, 4,5, false⟩, [67, 78, 41, 39, 29, 85, 84], ⟨457, true, (129547/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 4,8, true⟩, [67, 90, 97, 1, 45, 91, 85], ⟨478, true, (23797/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [67, 89, 97, 101, 50, 90, 81], ⟨569, true, (4069/31250)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [67, 2, 99, 39, 34, 30, 52], ⟨79, true, (43087/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [68, 3, 100, 40, 96, 86, 1], ⟨679, true, (31921/250000)⟩⟩]
def state10 : List Endpoint := [⟨679, true, (31921/250000)⟩, ⟨79, true, (43087/250000)⟩, ⟨569, true, (4069/31250)⟩, ⟨478, true, (23797/250000)⟩, ⟨457, true, (129547/1000000)⟩, ⟨237, true, (125211/1000000)⟩, ⟨678, true, (60589/500000)⟩, ⟨378, true, (155753/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 4,8, true⟩, [27, 45, 98, 100, 49, 48, 3], ⟨468, true, (25459/250000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 0,3, true⟩, [65, 84, 9, 30, 116, 78, 77], ⟨37, false, (528901/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 4,1, false⟩, [66, 85, 10, 31, 104, 50], ⟨147, true, (61457/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 4,9, false⟩, [67, 86, 11, 32, 34, 55, 89], ⟨479, true, (136631/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 5,1, false⟩, [68, 87, 12, 33, 34, 89], ⟨157, true, (64083/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [68, 22, 102, 105, 107, 36], ⟨246, true, (178721/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,8, false⟩, [69, 23, 103, 106, 105, 32], ⟨268, true, (88949/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [70, 24, 104, 107, 62, 103, 32], ⟨346, true, (25269/125000)⟩⟩]
def state11 : List Endpoint := [⟨346, true, (25269/125000)⟩, ⟨268, true, (88949/500000)⟩, ⟨246, true, (178721/1000000)⟩, ⟨157, true, (64083/500000)⟩, ⟨479, true, (136631/1000000)⟩, ⟨147, true, (61457/500000)⟩, ⟨37, false, (528901/1000000)⟩, ⟨468, true, (25459/250000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [71, 25, 105, 108, 111, 32, 31], ⟨368, true, (160951/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [72, 26, 106, 109, 77, 61], ⟨146, false, (113567/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 1,8, false⟩, [73, 27, 107, 110, 74, 60], ⟨168, false, (523453/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [71, 8, 53, 51, 104, 99, 95], ⟨579, true, (23861/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [71, 8, 103, 52, 123, 45, 120], ⟨17, true, (153611/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [32, 8, 55, 107, 108, 102, 61], ⟨478, true, (47873/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [24, 28, 29, 108, 126, 27], ⟨57, true, (30559/200000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,1, true⟩, [71, 97, 106, 22, 120, 114, 43], ⟨127, true, (43171/125000)⟩⟩]
def state12 : List Endpoint := [⟨127, true, (43171/125000)⟩, ⟨57, true, (30559/200000)⟩, ⟨478, true, (47873/500000)⟩, ⟨17, true, (153611/1000000)⟩, ⟨579, true, (23861/200000)⟩, ⟨168, false, (523453/1000000)⟩, ⟨146, false, (113567/200000)⟩, ⟨368, true, (160951/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨127, true, (43171/125000)⟩, ⟨57, true, (30559/200000)⟩, ⟨478, true, (47873/500000)⟩, ⟨17, true, (153611/1000000)⟩, ⟨579, true, (23861/200000)⟩, ⟨168, false, (523453/1000000)⟩, ⟨146, false, (113567/200000)⟩, ⟨368, true, (160951/1000000)⟩, ⟨346, true, (25269/125000)⟩, ⟨268, true, (88949/500000)⟩, ⟨246, true, (178721/1000000)⟩, ⟨479, true, (136631/1000000)⟩, ⟨147, true, (61457/500000)⟩, ⟨37, false, (528901/1000000)⟩, ⟨468, true, (25459/250000)⟩, ⟨679, true, (31921/250000)⟩, ⟨79, true, (43087/250000)⟩, ⟨678, true, (60589/500000)⟩, ⟨378, true, (155753/1000000)⟩, ⟨156, true, (190451/1000000)⟩, ⟨356, false, (564869/1000000)⟩, ⟨69, true, (57559/500000)⟩, ⟨16, true, (102839/1000000)⟩, ⟨56, true, (17189/100000)⟩, ⟨567, true, (101331/1000000)⟩, ⟨367, true, (32183/250000)⟩, ⟨467, true, (105457/1000000)⟩, ⟨169, true, (9123/62500)⟩, ⟨135, false, (864431/1000000)⟩, ⟨179, true, (147631/1000000)⟩, ⟨168, true, (306869/1000000)⟩, ⟨456, true, (69887/250000)⟩, ⟨129, true, (324073/1000000)⟩, ⟨279, true, (71839/500000)⟩, ⟨369, true, (157737/1000000)⟩, ⟨345, true, (135569/1000000)⟩, ⟨247, true, (33703/200000)⟩, ⟨137, true, (16301/125000)⟩, ⟨256, true, (1904/15625)⟩, ⟨78, true, (63489/500000)⟩, ⟨46, true, (10533/100000)⟩, ⟨248, true, (27187/250000)⟩, ⟨149, true, (122233/1000000)⟩, ⟨59, true, (109719/1000000)⟩, ⟨389, false, (18900781261/27500000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (1724531037/3437500000)⟩, ⟨345, false, (821840859/1562500000)⟩, ⟨289, false, (5743189381/6875000000)⟩, ⟨129, false, (629178210873/1100000000000)⟩, ⟨128, false, (5083934969/6250000000)⟩, ⟨258, false, (378763439841/500000000000)⟩, ⟨125, false, (20645771637/25000000000)⟩, ⟨249, false, (10649824243/12500000000)⟩, ⟨124, false, (5443245371/6250000000)⟩, ⟨245, false, (67949375909/100000000000)⟩, ⟨18, false, (36661/50000)⟩, ⟨14, false, (36661/50000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (181790472973/220000000000)⟩, ⟨38, false, (629311071473/1100000000000)⟩, ⟨35, false, (86671/100000)⟩, ⟨34, false, (82442468053/100000000000)⟩, ⟨29, false, (3096001193301/5500000000000)⟩, ⟨28, false, (3100700139201/5500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (510786070349/2200000000000)⟩, ⟨489, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (13047290001/100000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (380011681/800000000)⟩, ⟨269, true, (93/1000)⟩, ⟨128, true, (347/500)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32, 33, 35, 36, 37, 38, 44, 53, 54, 55, 57, 58, 59, 62, 63, 65, 68, 70, 72, 73, 74, 77, 78, 79, 80, 81, 82, 83, 84, 85, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 110, 111, 112, 113, 115, 116, 117, 119, 120, 121, 122, 123, 124, 125, 126, 128, 129, 130] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(3,8,9), 7, 2,6, true⟩, [44, 65, 73, 18, 83, 9, 78], ⟨267, true, (104487/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 1,6, false⟩, [45, 66, 74, 19, 75, 31, 28], ⟨167, true, (66971/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,8, false⟩, [8, 0, 28, 14, 43, 81, 11], ⟨278, true, (232407/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 4,1, true⟩, [9, 1, 29, 15, 9], ⟨147, false, (82109/250000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 2,3, false⟩, [9, 21, 70, 2, 88, 87, 86], ⟨237, true, (68029/500000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 2,9, false⟩, [10, 22, 71, 3, 37, 83, 53], ⟨279, false, (50253/125000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 3,1, false⟩, [11, 23, 72, 4, 80, 51], ⟨137, false, (78231/200000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 4,5, false⟩, [12, 24, 73, 5, 79, 38, 78], ⟨457, true, (67409/500000)⟩⟩]
def state13 : List Endpoint := [⟨457, true, (67409/500000)⟩, ⟨137, false, (78231/200000)⟩, ⟨279, false, (50253/125000)⟩, ⟨237, true, (68029/500000)⟩, ⟨147, false, (82109/250000)⟩, ⟨278, true, (232407/1000000)⟩, ⟨167, true, (66971/500000)⟩, ⟨267, true, (104487/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 67, [98, 68], ⟨58, true, (12073/31250)⟩⟩, ⟨.polynomial 68, [95, 33], ⟨35, true, (701181/1000000)⟩⟩, ⟨.polynomial 69, [9, 36], ⟨124, true, (358397/500000)⟩⟩, ⟨.polynomial 0, [10, 28], ⟨128, true, (146503/200000)⟩⟩, ⟨.polynomial 0, [62, 11], ⟨678, false, (202093/1000000)⟩⟩, ⟨.polynomial 70, [104, 53, 23], ⟨24, true, (377051/1000000)⟩⟩, ⟨.polynomial 71, [105, 37, 52], ⟨25, true, (193373/500000)⟩⟩, ⟨.polynomial 72, [106, 101, 14], ⟨27, true, (290487/1000000)⟩⟩]
def state14 : List Endpoint := [⟨27, true, (290487/1000000)⟩, ⟨25, true, (193373/500000)⟩, ⟨24, true, (377051/1000000)⟩, ⟨678, false, (202093/1000000)⟩, ⟨128, true, (146503/200000)⟩, ⟨124, true, (358397/500000)⟩, ⟨35, true, (701181/1000000)⟩, ⟨58, true, (12073/31250)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 73, [107, 101, 25], ⟨28, true, (181949/500000)⟩⟩, ⟨.polynomial 74, [106, 57, 25], ⟨34, true, (200241/500000)⟩⟩, ⟨.polynomial 75, [107, 40, 92], ⟨13, true, (288839/1000000)⟩⟩, ⟨.polynomial 76, [108, 105, 44], ⟨37, true, (78683/250000)⟩⟩, ⟨.polynomial 77, [109, 105, 27], ⟨38, true, (346951/1000000)⟩⟩, ⟨.polynomial 78, [110, 42, 55], ⟨39, true, (73171/200000)⟩⟩, ⟨.polynomial 79, [110, 23, 14], ⟨45, true, (380613/1000000)⟩⟩, ⟨.polynomial 80, [111, 39, 34], ⟨49, true, (401979/1000000)⟩⟩]
def state15 : List Endpoint := [⟨49, true, (401979/1000000)⟩, ⟨45, true, (380613/1000000)⟩, ⟨39, true, (73171/200000)⟩, ⟨38, true, (346951/1000000)⟩, ⟨37, true, (78683/250000)⟩, ⟨13, true, (288839/1000000)⟩, ⟨34, true, (200241/500000)⟩, ⟨28, true, (181949/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 81, [27, 63, 90], ⟨18, true, (373589/1000000)⟩⟩, ⟨.polynomial 82, [64, 41, 90], ⟨89, true, (196163/500000)⟩⟩, ⟨.polynomial 83, [21, 107, 101], ⟨235, true, (161029/500000)⟩⟩, ⟨.polynomial 1, [63, 108, 19], ⟨245, true, (396333/1000000)⟩⟩, ⟨.polynomial 84, [64, 61, 39], ⟨249, true, (56103/125000)⟩⟩, ⟨.polynomial 85, [67, 109, 48], ⟨125, true, (405307/1000000)⟩⟩, ⟨.polynomial 86, [80, 27, 96], ⟨127, false, (488023/1000000)⟩⟩, ⟨.polynomial 86, [81, 31, 97], ⟨278, false, (187531/500000)⟩⟩]
def state16 : List Endpoint := [⟨278, false, (187531/500000)⟩, ⟨127, false, (488023/1000000)⟩, ⟨125, true, (405307/1000000)⟩, ⟨249, true, (56103/125000)⟩, ⟨245, true, (396333/1000000)⟩, ⟨235, true, (161029/500000)⟩, ⟨89, true, (196163/500000)⟩, ⟨18, true, (373589/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 87, [112, 110, 59], ⟨129, true, (5187/15625)⟩⟩, ⟨.polynomial 88, [30, 66, 98], ⟨289, true, (93817/200000)⟩⟩, ⟨.polynomial 89, [109, 107, 38], ⟨359, true, (61061/200000)⟩⟩, ⟨.polynomial 90, [72, 53, 101], ⟨138, true, (379161/1000000)⟩⟩, ⟨.polynomial 91, [28, 62, 60], ⟨456, true, (170803/500000)⟩⟩, ⟨.polynomial 92, [63, 48, 52], ⟨469, true, (92443/250000)⟩⟩, ⟨.polynomial 2, [28, 125, 19, 81, 97], ⟨15, true, (29317/250000)⟩⟩, ⟨.polynomial 3, [29, 124, 128, 30, 99], ⟨56, true, (35357/200000)⟩⟩]
def state17 : List Endpoint := [⟨56, true, (35357/200000)⟩, ⟨15, true, (29317/250000)⟩, ⟨469, true, (92443/250000)⟩, ⟨456, true, (170803/500000)⟩, ⟨138, true, (379161/1000000)⟩, ⟨359, true, (61061/200000)⟩, ⟨289, true, (93817/200000)⟩, ⟨129, true, (5187/15625)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 93, [21, 125, 129, 15, 100], ⟨16, true, (107683/1000000)⟩⟩, ⟨.polynomial 4, [125, 82, 123, 30, 91], ⟨234, true, (119251/1000000)⟩⟩, ⟨.polynomial 94, [126, 8, 124, 9, 92], ⟨239, true, (99423/500000)⟩⟩, ⟨.polynomial 95, [32, 121, 14, 123, 92], ⟨246, true, (189521/1000000)⟩⟩, ⟨.polynomial 96, [124, 41, 32, 43, 13], ⟨268, true, (201121/1000000)⟩⟩, ⟨.polynomial 6, [35, 121, 24, 80, 107], ⟨358, true, (2723/20000)⟩⟩, ⟨.polynomial 7, [28, 117, 23, 122, 93], ⟨48, true, (34527/250000)⟩⟩, ⟨.polynomial 8, [36, 118, 88, 119, 102], ⟨148, true, (59493/500000)⟩⟩]
def state18 : List Endpoint := [⟨148, true, (59493/500000)⟩, ⟨48, true, (34527/250000)⟩, ⟨358, true, (2723/20000)⟩, ⟨268, true, (201121/1000000)⟩, ⟨246, true, (189521/1000000)⟩, ⟨239, true, (99423/500000)⟩, ⟨234, true, (119251/1000000)⟩, ⟨16, true, (107683/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨148, true, (59493/500000)⟩, ⟨48, true, (34527/250000)⟩, ⟨358, true, (2723/20000)⟩, ⟨268, true, (201121/1000000)⟩, ⟨246, true, (189521/1000000)⟩, ⟨239, true, (99423/500000)⟩, ⟨234, true, (119251/1000000)⟩, ⟨16, true, (107683/1000000)⟩, ⟨56, true, (35357/200000)⟩, ⟨15, true, (29317/250000)⟩, ⟨469, true, (92443/250000)⟩, ⟨456, true, (170803/500000)⟩, ⟨138, true, (379161/1000000)⟩, ⟨359, true, (61061/200000)⟩, ⟨289, true, (93817/200000)⟩, ⟨129, true, (5187/15625)⟩, ⟨278, false, (187531/500000)⟩, ⟨127, false, (488023/1000000)⟩, ⟨125, true, (405307/1000000)⟩, ⟨245, true, (396333/1000000)⟩, ⟨235, true, (161029/500000)⟩, ⟨89, true, (196163/500000)⟩, ⟨18, true, (373589/1000000)⟩, ⟨49, true, (401979/1000000)⟩, ⟨45, true, (380613/1000000)⟩, ⟨39, true, (73171/200000)⟩, ⟨38, true, (346951/1000000)⟩, ⟨37, true, (78683/250000)⟩, ⟨34, true, (200241/500000)⟩, ⟨28, true, (181949/500000)⟩, ⟨27, true, (290487/1000000)⟩, ⟨25, true, (193373/500000)⟩, ⟨24, true, (377051/1000000)⟩, ⟨678, false, (202093/1000000)⟩, ⟨128, true, (146503/200000)⟩, ⟨124, true, (358397/500000)⟩, ⟨35, true, (701181/1000000)⟩, ⟨457, true, (67409/500000)⟩, ⟨137, false, (78231/200000)⟩, ⟨279, false, (50253/125000)⟩, ⟨147, false, (82109/250000)⟩, ⟨278, true, (232407/1000000)⟩, ⟨267, true, (104487/1000000)⟩, ⟨127, true, (43171/125000)⟩, ⟨478, true, (47873/500000)⟩, ⟨579, true, (23861/200000)⟩, ⟨168, false, (523453/1000000)⟩, ⟨146, false, (113567/200000)⟩, ⟨479, true, (136631/1000000)⟩, ⟨147, true, (61457/500000)⟩, ⟨37, false, (528901/1000000)⟩, ⟨468, true, (25459/250000)⟩, ⟨378, true, (155753/1000000)⟩, ⟨356, false, (564869/1000000)⟩, ⟨567, true, (101331/1000000)⟩, ⟨367, true, (32183/250000)⟩, ⟨467, true, (105457/1000000)⟩, ⟨135, false, (864431/1000000)⟩, ⟨179, true, (147631/1000000)⟩, ⟨256, true, (1904/15625)⟩, ⟨78, true, (63489/500000)⟩, ⟨149, true, (122233/1000000)⟩, ⟨389, false, (18900781261/27500000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (1724531037/3437500000)⟩, ⟨289, false, (5743189381/6875000000)⟩, ⟨129, false, (629178210873/1100000000000)⟩, ⟨128, false, (5083934969/6250000000)⟩, ⟨258, false, (378763439841/500000000000)⟩, ⟨125, false, (20645771637/25000000000)⟩, ⟨249, false, (10649824243/12500000000)⟩, ⟨124, false, (5443245371/6250000000)⟩, ⟨245, false, (67949375909/100000000000)⟩, ⟨18, false, (36661/50000)⟩, ⟨14, false, (36661/50000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (181790472973/220000000000)⟩, ⟨38, false, (629311071473/1100000000000)⟩, ⟨35, false, (86671/100000)⟩, ⟨29, false, (3096001193301/5500000000000)⟩, ⟨28, false, (3100700139201/5500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (510786070349/2200000000000)⟩, ⟨489, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (380011681/800000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31, 32, 33, 34, 35, 36, 37, 38, 40, 41, 42, 44, 45, 47, 48, 50, 52, 53, 54, 59, 60, 61, 62, 66, 68, 72, 73, 74, 76, 77, 86, 87, 90, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 114, 115, 116, 117, 118, 119, 121, 122, 123, 124, 125, 126, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 139, 140] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 97, [19, 61, 35, 85, 70], ⟨145, true, (2111/15625)⟩⟩, ⟨.polynomial 98, [36, 57, 5, 50, 48], ⟨247, true, (34829/200000)⟩⟩, ⟨.polynomial 9, [38, 84, 11, 15, 59], ⟨59, true, (58427/500000)⟩⟩, ⟨.polynomial 99, [39, 57, 11, 92, 56], ⟨57, true, (154889/1000000)⟩⟩, ⟨.polynomial 11, [39, 86, 19, 3, 73], ⟨149, true, (13503/100000)⟩⟩, ⟨.polynomial 12, [40, 86, 48, 5, 72], ⟨147, true, (13247/100000)⟩⟩, ⟨.polynomial 100, [24, 87, 49, 89, 73], ⟨157, true, (36229/250000)⟩⟩, ⟨.polynomial 13, [41, 89, 22, 90, 76], ⟨189, true, (175821/1000000)⟩⟩]
def state19 : List Endpoint := [⟨189, true, (175821/1000000)⟩, ⟨157, true, (36229/250000)⟩, ⟨147, true, (13247/100000)⟩, ⟨149, true, (13503/100000)⟩, ⟨57, true, (154889/1000000)⟩, ⟨59, true, (58427/500000)⟩, ⟨247, true, (34829/200000)⟩, ⟨145, true, (2111/15625)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 101, [38, 89, 68, 51, 24], ⟨17, true, (188953/1000000)⟩⟩, ⟨.polynomial 102, [82, 25, 38, 90, 43], ⟨78, false, (329223/1000000)⟩⟩, ⟨.polynomial 15, [105, 10, 44, 100, 73], ⟨248, true, (114767/1000000)⟩⟩, ⟨.polynomial 16, [0, 94, 45, 97, 79], ⟨148, true, (7819/62500)⟩⟩, ⟨.polynomial 18, [32, 113, 101, 44, 106, 40, 87], ⟨237, true, (29641/200000)⟩⟩, ⟨.polynomial 103, [1, 44, 47, 37, 2, 22, 84], ⟨58, true, (195567/500000)⟩⟩, ⟨.polynomial 20, [49, 112, 2, 117, 3, 21, 81], ⟨46, true, (111447/1000000)⟩⟩, ⟨.polynomial 21, [3, 45, 49, 116, 4, 6, 86], ⟨78, true, (144847/1000000)⟩⟩]
def state20 : List Endpoint := [⟨78, true, (144847/1000000)⟩, ⟨46, true, (111447/1000000)⟩, ⟨58, true, (195567/500000)⟩, ⟨237, true, (29641/200000)⟩, ⟨148, true, (7819/62500)⟩, ⟨248, true, (114767/1000000)⟩, ⟨78, false, (329223/1000000)⟩, ⟨17, true, (188953/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 104, [102, 43, 18, 117, 106, 12, 6], ⟨345, true, (2139/12500)⟩⟩, ⟨.polynomial 105, [35, 115, 110, 3, 76, 39, 97], ⟨156, true, (212133/1000000)⟩⟩, ⟨.polynomial 22, [111, 2, 60, 40, 61, 116, 98], ⟨167, true, (150107/1000000)⟩⟩, ⟨.polynomial 23, [112, 40, 111, 41, 34, 117, 99], ⟨169, true, (181109/1000000)⟩⟩, ⟨.polynomial 106, [5, 35, 30, 124, 43, 113, 91], ⟨69, true, (12489/100000)⟩⟩, ⟨.polynomial 28, [57, 113, 34, 124, 18, 117, 97], ⟨256, true, (31607/250000)⟩⟩, ⟨.polynomial 107, [104, 20, 17, 116, 107, 65, 61], ⟨145, true, (30283/200000)⟩⟩, ⟨.polynomial 108, [125, 37, 121, 28, 49, 115, 102], ⟨368, true, (167671/1000000)⟩⟩]
def state21 : List Endpoint := [⟨368, true, (167671/1000000)⟩, ⟨145, true, (30283/200000)⟩, ⟨256, true, (31607/250000)⟩, ⟨69, true, (12489/100000)⟩, ⟨169, true, (181109/1000000)⟩, ⟨167, true, (150107/1000000)⟩, ⟨156, true, (212133/1000000)⟩, ⟨345, true, (2139/12500)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 109, [33, 111, 106, 51, 124, 113, 62], ⟨59, true, (62411/500000)⟩⟩, ⟨.polynomial 29, [59, 112, 17, 12, 40, 77, 90], ⟨137, true, (43659/250000)⟩⟩, ⟨.polynomial 110, [42, 73, 107, 30, 60, 82, 69], ⟨468, false, (5343/15625)⟩⟩, ⟨.polynomial 111, [20, 78, 108, 38, 110, 83, 74], ⟨578, true, (1954/15625)⟩⟩, ⟨.polynomial 112, [62, 73, 20, 122, 43, 0, 93], ⟨157, true, (43471/250000)⟩⟩, ⟨.polynomial 113, [12, 110, 115, 3, 119, 0, 69], ⟨358, true, (147141/1000000)⟩⟩, ⟨.polynomial 33, [61, 111, 124, 52, 60, 113, 97], ⟨57, true, (84921/500000)⟩⟩, ⟨.polynomial 34, [59, 112, 132, 43, 58, 19, 104], ⟨347, true, (38147/250000)⟩⟩]
def state22 : List Endpoint := [⟨347, true, (38147/250000)⟩, ⟨57, true, (84921/500000)⟩, ⟨358, true, (147141/1000000)⟩, ⟨157, true, (43471/250000)⟩, ⟨578, true, (1954/15625)⟩, ⟨468, false, (5343/15625)⟩, ⟨137, true, (43659/250000)⟩, ⟨59, true, (62411/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨347, true, (38147/250000)⟩, ⟨57, true, (84921/500000)⟩, ⟨358, true, (147141/1000000)⟩, ⟨157, true, (43471/250000)⟩, ⟨468, false, (5343/15625)⟩, ⟨137, true, (43659/250000)⟩, ⟨59, true, (62411/500000)⟩, ⟨368, true, (167671/1000000)⟩, ⟨145, true, (30283/200000)⟩, ⟨256, true, (31607/250000)⟩, ⟨69, true, (12489/100000)⟩, ⟨169, true, (181109/1000000)⟩, ⟨167, true, (150107/1000000)⟩, ⟨156, true, (212133/1000000)⟩, ⟨78, true, (144847/1000000)⟩, ⟨46, true, (111447/1000000)⟩, ⟨237, true, (29641/200000)⟩, ⟨148, true, (7819/62500)⟩, ⟨248, true, (114767/1000000)⟩, ⟨17, true, (188953/1000000)⟩, ⟨189, true, (175821/1000000)⟩, ⟨147, true, (13247/100000)⟩, ⟨149, true, (13503/100000)⟩, ⟨48, true, (34527/250000)⟩, ⟨268, true, (201121/1000000)⟩, ⟨246, true, (189521/1000000)⟩, ⟨234, true, (119251/1000000)⟩, ⟨16, true, (107683/1000000)⟩, ⟨56, true, (35357/200000)⟩, ⟨469, true, (92443/250000)⟩, ⟨456, true, (170803/500000)⟩, ⟨359, true, (61061/200000)⟩, ⟨127, false, (488023/1000000)⟩, ⟨125, true, (405307/1000000)⟩, ⟨245, true, (396333/1000000)⟩, ⟨18, true, (373589/1000000)⟩, ⟨39, true, (73171/200000)⟩, ⟨37, true, (78683/250000)⟩, ⟨678, false, (202093/1000000)⟩, ⟨128, true, (146503/200000)⟩, ⟨124, true, (358397/500000)⟩, ⟨35, true, (701181/1000000)⟩, ⟨457, true, (67409/500000)⟩, ⟨278, true, (232407/1000000)⟩, ⟨267, true, (104487/1000000)⟩, ⟨478, true, (47873/500000)⟩, ⟨579, true, (23861/200000)⟩, ⟨168, false, (523453/1000000)⟩, ⟨146, false, (113567/200000)⟩, ⟨479, true, (136631/1000000)⟩, ⟨37, false, (528901/1000000)⟩, ⟨378, true, (155753/1000000)⟩, ⟨567, true, (101331/1000000)⟩, ⟨367, true, (32183/250000)⟩, ⟨467, true, (105457/1000000)⟩, ⟨179, true, (147631/1000000)⟩, ⟨389, false, (18900781261/27500000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (1724531037/3437500000)⟩, ⟨289, false, (5743189381/6875000000)⟩, ⟨129, false, (629178210873/1100000000000)⟩, ⟨128, false, (5083934969/6250000000)⟩, ⟨258, false, (378763439841/500000000000)⟩, ⟨125, false, (20645771637/25000000000)⟩, ⟨249, false, (10649824243/12500000000)⟩, ⟨124, false, (5443245371/6250000000)⟩, ⟨245, false, (67949375909/100000000000)⟩, ⟨18, false, (36661/50000)⟩, ⟨14, false, (36661/50000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (181790472973/220000000000)⟩, ⟨38, false, (629311071473/1100000000000)⟩, ⟨35, false, (86671/100000)⟩, ⟨29, false, (3096001193301/5500000000000)⟩, ⟨28, false, (3100700139201/5500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (510786070349/2200000000000)⟩, ⟨489, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (380011681/800000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 19, 20, 21, 23, 24, 26, 27, 33, 35, 36, 38, 39, 40, 42, 43, 45, 49, 50, 51, 54, 57, 59, 65, 66, 67, 68, 69, 73, 74, 76, 77, 78, 79, 80, 82, 84, 86, 87, 88, 90, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 133, 134, 135, 136] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 35, [37, 20, 81, 35, 36, 75, 57], ⟨79, true, (89931/500000)⟩⟩, ⟨.polynomial 114, [26, 76, 55, 40, 45, 18, 48], ⟨247, true, (206219/1000000)⟩⟩, ⟨.polynomial 38, [19, 46, 41, 56, 20, 14, 67], ⟨678, true, (123487/1000000)⟩⟩, ⟨.polynomial 38, [68, 41, 20, 47, 21, 15, 42], ⟨467, false, (39783/200000)⟩⟩, ⟨.polynomial 39, [84, 57, 6, 58, 88, 56, 42], ⟨345, true, (182653/1000000)⟩⟩, ⟨.polynomial 115, [39, 80, 13, 48, 38, 50, 70], ⟨578, true, (25457/200000)⟩⟩, ⟨.polynomial 116, [17, 51, 35, 81, 28, 3, 54], ⟨789, true, (7529/62500)⟩⟩, ⟨.polynomial 41, [98, 0, 46, 88, 96, 62, 64], ⟨279, true, (167337/1000000)⟩⟩]
def state23 : List Endpoint := [⟨279, true, (167337/1000000)⟩, ⟨789, true, (7529/62500)⟩, ⟨578, true, (25457/200000)⟩, ⟨345, true, (182653/1000000)⟩, ⟨467, false, (39783/200000)⟩, ⟨678, true, (123487/1000000)⟩, ⟨247, true, (206219/1000000)⟩, ⟨79, true, (89931/500000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 42, [104, 100, 32], ⟨28, true, (387121/1000000)⟩⟩, ⟨.polynomial 43, [105, 19, 95], ⟨29, true, (31089/100000)⟩⟩, ⟨.polynomial 117, [105, 37, 92], ⟨13, true, (293683/1000000)⟩⟩, ⟨.polynomial 45, [106, 103, 18], ⟨38, true, (353671/1000000)⟩⟩, ⟨.polynomial 47, [106, 13, 54], ⟨45, true, (19883/50000)⟩⟩, ⟨.polynomial 48, [107, 32, 34], ⟨14, true, (414423/1000000)⟩⟩, ⟨.polynomial 49, [108, 13, 63], ⟨49, true, (409493/1000000)⟩⟩, ⟨.polynomial 50, [16, 29, 9], ⟨58, true, (220987/500000)⟩⟩]
def state24 : List Endpoint := [⟨58, true, (220987/500000)⟩, ⟨49, true, (409493/1000000)⟩, ⟨14, true, (414423/1000000)⟩, ⟨45, true, (19883/50000)⟩, ⟨38, true, (353671/1000000)⟩, ⟨13, true, (293683/1000000)⟩, ⟨29, true, (31089/100000)⟩, ⟨28, true, (387121/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 51, [35, 30, 91], ⟨18, true, (1067/2500)⟩⟩, ⟨.polynomial 118, [33, 105, 100], ⟨235, true, (66841/200000)⟩⟩, ⟨.polynomial 53, [16, 10, 67], ⟨249, true, (510187/1000000)⟩⟩, ⟨.polynomial 54, [28, 106, 32], ⟨125, true, (431561/1000000)⟩⟩, ⟨.polynomial 55, [107, 64, 32], ⟨127, true, (173797/500000)⟩⟩, ⟨.polynomial 56, [108, 107, 32], ⟨129, true, (367109/1000000)⟩⟩, ⟨.polynomial 58, [65, 14, 15], ⟨289, true, (32513/62500)⟩⟩, ⟨.polynomial 59, [23, 104, 72], ⟨349, true, (382219/1000000)⟩⟩]
def state25 : List Endpoint := [⟨349, true, (382219/1000000)⟩, ⟨289, true, (32513/62500)⟩, ⟨129, true, (367109/1000000)⟩, ⟨127, true, (173797/500000)⟩, ⟨125, true, (431561/1000000)⟩, ⟨249, true, (510187/1000000)⟩, ⟨235, true, (66841/200000)⟩, ⟨18, true, (1067/2500)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 60, [29, 75, 99], ⟨138, true, (423389/1000000)⟩⟩, ⟨.polynomial 61, [76, 106, 18], ⟨389, true, (369217/1000000)⟩⟩, ⟨.polynomial 63, [38, 101, 23], ⟨168, true, (183297/500000)⟩⟩, ⟨.polynomial 64, [13, 96], ⟨15, true, (1349/10000)⟩⟩, ⟨.polynomial 119, [24, 32], ⟨478, false, (29879/100000)⟩⟩, ⟨.polynomial 120, [67, 0], ⟨468, false, (8921/31250)⟩⟩, ⟨.polynomial 65, [8, 62], ⟨179, true, (191979/1000000)⟩⟩, ⟨.polynomial 121, [61, 79], ⟨145, true, (151991/1000000)⟩⟩]
def state26 : List Endpoint := [⟨145, true, (151991/1000000)⟩, ⟨179, true, (191979/1000000)⟩, ⟨468, false, (8921/31250)⟩, ⟨478, false, (29879/100000)⟩, ⟨15, true, (1349/10000)⟩, ⟨168, true, (183297/500000)⟩, ⟨389, true, (369217/1000000)⟩, ⟨138, true, (423389/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 122, [0], ⟨134, false, (848009/1000000)⟩⟩, ⟨.polynomial 66, [28], ⟨135, false, (817347/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [108, 58, 126, 130, 128, 32, 79], ⟨467, true, (112129/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [108, 121, 45, 131, 76, 17, 66], ⟨356, true, (2357/6250)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [109, 122, 46, 132, 73, 52, 117], ⟨367, true, (141881/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,8, false⟩, [110, 123, 47, 133, 25, 126, 11], ⟨368, true, (1817/10000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [110, 2, 66, 133, 61, 122, 118], ⟨468, true, (112627/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [111, 122, 40, 76, 62, 123, 119], ⟨478, true, (1223/12500)⟩⟩]
def state27 : List Endpoint := [⟨478, true, (1223/12500)⟩, ⟨468, true, (112627/1000000)⟩, ⟨368, true, (1817/10000)⟩, ⟨367, true, (141881/1000000)⟩, ⟨356, true, (2357/6250)⟩, ⟨467, true, (112129/1000000)⟩, ⟨135, false, (817347/1000000)⟩, ⟨134, false, (848009/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨478, true, (1223/12500)⟩, ⟨468, true, (112627/1000000)⟩, ⟨368, true, (1817/10000)⟩, ⟨367, true, (141881/1000000)⟩, ⟨467, true, (112129/1000000)⟩, ⟨135, false, (817347/1000000)⟩, ⟨134, false, (848009/1000000)⟩, ⟨145, true, (151991/1000000)⟩, ⟨179, true, (191979/1000000)⟩, ⟨468, false, (8921/31250)⟩, ⟨15, true, (1349/10000)⟩, ⟨168, true, (183297/500000)⟩, ⟨389, true, (369217/1000000)⟩, ⟨138, true, (423389/1000000)⟩, ⟨349, true, (382219/1000000)⟩, ⟨289, true, (32513/62500)⟩, ⟨129, true, (367109/1000000)⟩, ⟨127, true, (173797/500000)⟩, ⟨125, true, (431561/1000000)⟩, ⟨249, true, (510187/1000000)⟩, ⟨235, true, (66841/200000)⟩, ⟨18, true, (1067/2500)⟩, ⟨58, true, (220987/500000)⟩, ⟨49, true, (409493/1000000)⟩, ⟨45, true, (19883/50000)⟩, ⟨38, true, (353671/1000000)⟩, ⟨13, true, (293683/1000000)⟩, ⟨29, true, (31089/100000)⟩, ⟨28, true, (387121/1000000)⟩, ⟨279, true, (167337/1000000)⟩, ⟨789, true, (7529/62500)⟩, ⟨578, true, (25457/200000)⟩, ⟨247, true, (206219/1000000)⟩, ⟨347, true, (38147/250000)⟩, ⟨358, true, (147141/1000000)⟩, ⟨157, true, (43471/250000)⟩, ⟨137, true, (43659/250000)⟩, ⟨59, true, (62411/500000)⟩, ⟨256, true, (31607/250000)⟩, ⟨167, true, (150107/1000000)⟩, ⟨78, true, (144847/1000000)⟩, ⟨46, true, (111447/1000000)⟩, ⟨237, true, (29641/200000)⟩, ⟨148, true, (7819/62500)⟩, ⟨248, true, (114767/1000000)⟩, ⟨17, true, (188953/1000000)⟩, ⟨189, true, (175821/1000000)⟩, ⟨147, true, (13247/100000)⟩, ⟨149, true, (13503/100000)⟩, ⟨234, true, (119251/1000000)⟩, ⟨469, true, (92443/250000)⟩, ⟨456, true, (170803/500000)⟩, ⟨359, true, (61061/200000)⟩, ⟨127, false, (488023/1000000)⟩, ⟨128, true, (146503/200000)⟩, ⟨124, true, (358397/500000)⟩, ⟨35, true, (701181/1000000)⟩, ⟨267, true, (104487/1000000)⟩, ⟨579, true, (23861/200000)⟩, ⟨37, false, (528901/1000000)⟩, ⟨389, false, (18900781261/27500000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (1724531037/3437500000)⟩, ⟨289, false, (5743189381/6875000000)⟩, ⟨129, false, (629178210873/1100000000000)⟩, ⟨128, false, (5083934969/6250000000)⟩, ⟨258, false, (378763439841/500000000000)⟩, ⟨125, false, (20645771637/25000000000)⟩, ⟨249, false, (10649824243/12500000000)⟩, ⟨124, false, (5443245371/6250000000)⟩, ⟨245, false, (67949375909/100000000000)⟩, ⟨18, false, (36661/50000)⟩, ⟨14, false, (36661/50000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (181790472973/220000000000)⟩, ⟨38, false, (629311071473/1100000000000)⟩, ⟨35, false, (86671/100000)⟩, ⟨29, false, (3096001193301/5500000000000)⟩, ⟨28, false, (3100700139201/5500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (510786070349/2200000000000)⟩, ⟨489, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (380011681/800000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 30, 31, 32, 33, 34, 38, 40, 42, 43, 45, 46, 49, 52, 54, 55, 56, 57, 58, 59, 60, 61, 62, 66, 69, 70, 71, 72, 79, 80, 81, 84, 86, 90, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 5,9, false⟩, [59, 3, 97, 99, 37, 52, 58], ⟨569, true, (15349/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [76, 3, 97, 100, 57, 23], ⟨56, true, (185829/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,1, true⟩, [77, 4, 98, 101, 28, 23], ⟨16, true, (366/3125)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [78, 5, 99, 102, 79, 37], ⟨356, false, (561009/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,8, false⟩, [76, 51, 49, 102, 32, 48, 58], ⟨278, true, (121163/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [77, 52, 50, 103, 30, 93, 18], ⟨378, true, (91/500)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 6,8, false⟩, [78, 53, 51, 104, 102, 7, 17], ⟨678, true, (132759/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 7, 4,5, false⟩, [78, 86, 47, 52, 31, 14, 91], ⟨457, true, (2239/15625)⟩⟩]
def state28 : List Endpoint := [⟨457, true, (2239/15625)⟩, ⟨678, true, (132759/1000000)⟩, ⟨378, true, (91/500)⟩, ⟨278, true, (121163/500000)⟩, ⟨356, false, (561009/1000000)⟩, ⟨16, true, (366/3125)⟩, ⟨56, true, (185829/1000000)⟩, ⟨569, true, (15349/100000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [78, 0, 100, 40, 35, 31, 45], ⟨79, true, (203023/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [79, 1, 101, 41, 99, 59, 8], ⟨679, true, (74619/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,8, false⟩, [63, 49, 67, 101, 64, 5], ⟨268, true, (50753/250000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 5,1, false⟩, [76, 22, 0, 102, 29, 92], ⟨156, true, (221039/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 1,8, false⟩, [77, 23, 1, 103, 77], ⟨168, false, (258709/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 1,9, true⟩, [78, 24, 2, 104, 29, 59], ⟨169, true, (185549/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 0,1, true⟩, [79, 93, 9, 31, 115, 35], ⟨17, true, (48253/250000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 0,8, true⟩, [80, 94, 10, 32, 43, 86], ⟨78, false, (72953/250000)⟩⟩]
def state29 : List Endpoint := [⟨78, false, (72953/250000)⟩, ⟨17, true, (48253/250000)⟩, ⟨169, true, (185549/1000000)⟩, ⟨168, false, (258709/500000)⟩, ⟨156, true, (221039/1000000)⟩, ⟨268, true, (50753/250000)⟩, ⟨679, true, (74619/500000)⟩, ⟨79, true, (203023/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(2,8,1), 7, 2,4, true⟩, [81, 95, 11, 33, 85, 60], ⟨247, false, (5471/15625)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 2,1, false⟩, [82, 96, 12, 34, 82], ⟨127, false, (59763/125000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 4,1, false⟩, [83, 97, 13, 35, 73, 61], ⟨147, true, (13541/100000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [83, 5, 109, 110, 74, 38], ⟨246, true, (99749/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,8, false⟩, [84, 6, 110, 111, 74, 35], ⟨268, true, (50921/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [85, 7, 111, 112, 70, 110, 35], ⟨346, true, (54963/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [86, 8, 112, 113, 115, 35, 34], ⟨368, true, (191629/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [87, 9, 113, 114, 92, 71], ⟨146, false, (282877/500000)⟩⟩]
def state30 : List Endpoint := [⟨146, false, (282877/500000)⟩, ⟨368, true, (191629/1000000)⟩, ⟨346, true, (54963/250000)⟩, ⟨268, true, (50921/250000)⟩, ⟨246, true, (99749/500000)⟩, ⟨147, true, (13541/100000)⟩, ⟨127, false, (59763/125000)⟩, ⟨247, false, (5471/15625)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨146, false, (282877/500000)⟩, ⟨368, true, (191629/1000000)⟩, ⟨346, true, (54963/250000)⟩, ⟨268, true, (50921/250000)⟩, ⟨246, true, (99749/500000)⟩, ⟨147, true, (13541/100000)⟩, ⟨127, false, (59763/125000)⟩, ⟨247, false, (5471/15625)⟩, ⟨78, false, (72953/250000)⟩, ⟨17, true, (48253/250000)⟩, ⟨169, true, (185549/1000000)⟩, ⟨168, false, (258709/500000)⟩, ⟨156, true, (221039/1000000)⟩, ⟨679, true, (74619/500000)⟩, ⟨79, true, (203023/1000000)⟩, ⟨678, true, (132759/1000000)⟩, ⟨378, true, (91/500)⟩, ⟨356, false, (561009/1000000)⟩, ⟨16, true, (366/3125)⟩, ⟨56, true, (185829/1000000)⟩, ⟨478, true, (1223/12500)⟩, ⟨468, true, (112627/1000000)⟩, ⟨367, true, (141881/1000000)⟩, ⟨467, true, (112129/1000000)⟩, ⟨135, false, (817347/1000000)⟩, ⟨134, false, (848009/1000000)⟩, ⟨145, true, (151991/1000000)⟩, ⟨179, true, (191979/1000000)⟩, ⟨468, false, (8921/31250)⟩, ⟨15, true, (1349/10000)⟩, ⟨168, true, (183297/500000)⟩, ⟨138, true, (423389/1000000)⟩, ⟨129, true, (367109/1000000)⟩, ⟨235, true, (66841/200000)⟩, ⟨58, true, (220987/500000)⟩, ⟨279, true, (167337/1000000)⟩, ⟨789, true, (7529/62500)⟩, ⟨578, true, (25457/200000)⟩, ⟨247, true, (206219/1000000)⟩, ⟨347, true, (38147/250000)⟩, ⟨157, true, (43471/250000)⟩, ⟨137, true, (43659/250000)⟩, ⟨256, true, (31607/250000)⟩, ⟨78, true, (144847/1000000)⟩, ⟨46, true, (111447/1000000)⟩, ⟨237, true, (29641/200000)⟩, ⟨248, true, (114767/1000000)⟩, ⟨149, true, (13503/100000)⟩, ⟨469, true, (92443/250000)⟩, ⟨456, true, (170803/500000)⟩, ⟨359, true, (61061/200000)⟩, ⟨128, true, (146503/200000)⟩, ⟨579, true, (23861/200000)⟩, ⟨389, false, (18900781261/27500000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (1724531037/3437500000)⟩, ⟨289, false, (5743189381/6875000000)⟩, ⟨129, false, (629178210873/1100000000000)⟩, ⟨128, false, (5083934969/6250000000)⟩, ⟨258, false, (378763439841/500000000000)⟩, ⟨125, false, (20645771637/25000000000)⟩, ⟨249, false, (10649824243/12500000000)⟩, ⟨124, false, (5443245371/6250000000)⟩, ⟨245, false, (67949375909/100000000000)⟩, ⟨18, false, (36661/50000)⟩, ⟨14, false, (36661/50000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (181790472973/220000000000)⟩, ⟨38, false, (629311071473/1100000000000)⟩, ⟨35, false, (86671/100000)⟩, ⟨29, false, (3096001193301/5500000000000)⟩, ⟨28, false, (3100700139201/5500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (510786070349/2200000000000)⟩, ⟨489, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 17, 18, 20, 21, 22, 24, 25, 27, 28, 29, 30, 31, 32, 33, 34, 35, 37, 40, 44, 46, 53, 54, 55, 56, 57, 59, 60, 62, 64, 65, 66, 68, 72, 74, 75, 76, 78, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [57, 10, 82, 83, 84, 40, 52], ⟨567, true, (27607/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [26, 6, 42, 40, 51, 77, 74], ⟨579, true, (1269/10000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,1, true⟩, [55, 38, 80, 18, 89, 53, 34], ⟨127, true, (363697/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,6, true⟩, [56, 39, 81, 19, 89, 6, 85], ⟨267, true, (13497/125000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 1,6, false⟩, [57, 40, 82, 20, 83, 34, 14], ⟨167, true, (154527/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,8, false⟩, [5, 0, 28, 10, 51, 56, 8], ⟨278, true, (129241/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,8, false⟩, [6, 1, 29, 11, 87, 37, 7], ⟨378, true, (182087/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 4,1, true⟩, [7, 2, 30, 12, 7], ⟨147, false, (149549/500000)⟩⟩]
def state31 : List Endpoint := [⟨147, false, (149549/500000)⟩, ⟨378, true, (182087/1000000)⟩, ⟨278, true, (129241/500000)⟩, ⟨167, true, (154527/1000000)⟩, ⟨267, true, (13497/125000)⟩, ⟨127, true, (363697/1000000)⟩, ⟨579, true, (1269/10000)⟩, ⟨567, true, (27607/250000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(1,6,8), 7, 2,9, false⟩, [19, 23, 80, 3, 40, 90, 64], ⟨279, false, (44997/125000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 4,5, false⟩, [20, 24, 81, 4, 35, 58, 86], ⟨457, true, (152819/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 4,9, false⟩, [21, 25, 82, 5, 57, 58, 85], ⟨479, true, (15353/100000)⟩⟩, ⟨.polynomial 68, [100, 10], ⟨35, true, (355139/500000)⟩⟩, ⟨.polynomial 69, [8, 35], ⟨124, true, (145391/200000)⟩⟩, ⟨.polynomial 0, [9, 28], ⟨128, true, (149517/200000)⟩⟩, ⟨.polynomial 0, [72, 10], ⟨678, false, (49651/250000)⟩⟩, ⟨.polynomial 70, [107, 59, 19], ⟨24, true, (80789/200000)⟩⟩]
def state32 : List Endpoint := [⟨24, true, (80789/200000)⟩, ⟨678, false, (49651/250000)⟩, ⟨128, true, (149517/200000)⟩, ⟨124, true, (145391/200000)⟩, ⟨35, true, (355139/500000)⟩, ⟨479, true, (15353/100000)⟩, ⟨457, true, (152819/1000000)⟩, ⟨279, false, (44997/125000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 71, [108, 35, 58], ⟨25, true, (405257/1000000)⟩⟩, ⟨.polynomial 72, [109, 106, 13], ⟨27, true, (36747/125000)⟩⟩, ⟨.polynomial 73, [110, 106, 21], ⟨28, true, (97421/250000)⟩⟩, ⟨.polynomial 74, [110, 63, 21], ⟨34, true, (424299/1000000)⟩⟩, ⟨.polynomial 75, [111, 38, 99], ⟨13, true, (3789/12500)⟩⟩, ⟨.polynomial 76, [112, 110, 43], ⟨37, true, (327881/1000000)⟩⟩, ⟨.polynomial 77, [113, 110, 23], ⟨38, true, (377629/1000000)⟩⟩, ⟨.polynomial 81, [32, 66, 95], ⟨18, true, (430859/1000000)⟩⟩]
def state33 : List Endpoint := [⟨18, true, (430859/1000000)⟩, ⟨38, true, (377629/1000000)⟩, ⟨37, true, (327881/1000000)⟩, ⟨13, true, (3789/12500)⟩, ⟨34, true, (424299/1000000)⟩, ⟨28, true, (97421/250000)⟩, ⟨27, true, (36747/125000)⟩, ⟨25, true, (405257/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 82, [67, 38, 60], ⟨89, true, (234167/500000)⟩⟩, ⟨.polynomial 1, [63, 109, 15], ⟨245, true, (226019/500000)⟩⟩, ⟨.polynomial 85, [68, 109, 38], ⟨125, true, (440467/1000000)⟩⟩, ⟨.polynomial 123, [33, 110, 23], ⟨167, false, (34641/125000)⟩⟩, ⟨.polynomial 124, [86, 111, 31], ⟨168, false, (258373/500000)⟩⟩, ⟨.polynomial 86, [87, 23, 101], ⟨127, false, (115487/250000)⟩⟩, ⟨.polynomial 86, [88, 27, 102], ⟨278, false, (356733/1000000)⟩⟩, ⟨.polynomial 87, [114, 113, 41], ⟨129, true, (371549/1000000)⟩⟩]
def state34 : List Endpoint := [⟨129, true, (371549/1000000)⟩, ⟨278, false, (356733/1000000)⟩, ⟨127, false, (115487/250000)⟩, ⟨168, false, (258373/500000)⟩, ⟨167, false, (34641/125000)⟩, ⟨125, true, (440467/1000000)⟩, ⟨245, true, (226019/500000)⟩, ⟨89, true, (234167/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 89, [112, 110, 30], ⟨359, true, (3129/10000)⟩⟩, ⟨.polynomial 90, [74, 26, 105], ⟨138, true, (449723/1000000)⟩⟩, ⟨.polynomial 91, [24, 57, 33], ⟨456, true, (23461/62500)⟩⟩, ⟨.polynomial 92, [58, 24, 48], ⟨469, true, (414897/1000000)⟩⟩, ⟨.polynomial 125, [35, 73, 51], ⟨568, true, (46309/125000)⟩⟩, ⟨.polynomial 3, [25, 125, 128, 71, 105], ⟨56, true, (46827/250000)⟩⟩, ⟨.polynomial 93, [17, 126, 129, 14, 106], ⟨16, true, (59657/500000)⟩⟩, ⟨.polynomial 4, [126, 85, 124, 26, 97], ⟨234, true, (122477/1000000)⟩⟩]
def state35 : List Endpoint := [⟨234, true, (122477/1000000)⟩, ⟨16, true, (59657/500000)⟩, ⟨56, true, (46827/250000)⟩, ⟨568, true, (46309/125000)⟩, ⟨469, true, (414897/1000000)⟩, ⟨456, true, (23461/62500)⟩, ⟨138, true, (449723/1000000)⟩, ⟨359, true, (3129/10000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨234, true, (122477/1000000)⟩, ⟨16, true, (59657/500000)⟩, ⟨56, true, (46827/250000)⟩, ⟨568, true, (46309/125000)⟩, ⟨469, true, (414897/1000000)⟩, ⟨456, true, (23461/62500)⟩, ⟨138, true, (449723/1000000)⟩, ⟨359, true, (3129/10000)⟩, ⟨129, true, (371549/1000000)⟩, ⟨278, false, (356733/1000000)⟩, ⟨127, false, (115487/250000)⟩, ⟨168, false, (258373/500000)⟩, ⟨167, false, (34641/125000)⟩, ⟨125, true, (440467/1000000)⟩, ⟨245, true, (226019/500000)⟩, ⟨89, true, (234167/500000)⟩, ⟨18, true, (430859/1000000)⟩, ⟨38, true, (377629/1000000)⟩, ⟨37, true, (327881/1000000)⟩, ⟨13, true, (3789/12500)⟩, ⟨34, true, (424299/1000000)⟩, ⟨28, true, (97421/250000)⟩, ⟨27, true, (36747/125000)⟩, ⟨25, true, (405257/1000000)⟩, ⟨24, true, (80789/200000)⟩, ⟨678, false, (49651/250000)⟩, ⟨128, true, (149517/200000)⟩, ⟨124, true, (145391/200000)⟩, ⟨35, true, (355139/500000)⟩, ⟨457, true, (152819/1000000)⟩, ⟨279, false, (44997/125000)⟩, ⟨147, false, (149549/500000)⟩, ⟨378, true, (182087/1000000)⟩, ⟨278, true, (129241/500000)⟩, ⟨267, true, (13497/125000)⟩, ⟨127, true, (363697/1000000)⟩, ⟨579, true, (1269/10000)⟩, ⟨567, true, (27607/250000)⟩, ⟨146, false, (282877/500000)⟩, ⟨368, true, (191629/1000000)⟩, ⟨247, false, (5471/15625)⟩, ⟨78, false, (72953/250000)⟩, ⟨679, true, (74619/500000)⟩, ⟨356, false, (561009/1000000)⟩, ⟨478, true, (1223/12500)⟩, ⟨468, true, (112627/1000000)⟩, ⟨367, true, (141881/1000000)⟩, ⟨467, true, (112129/1000000)⟩, ⟨135, false, (817347/1000000)⟩, ⟨145, true, (151991/1000000)⟩, ⟨179, true, (191979/1000000)⟩, ⟨468, false, (8921/31250)⟩, ⟨15, true, (1349/10000)⟩, ⟨235, true, (66841/200000)⟩, ⟨58, true, (220987/500000)⟩, ⟨279, true, (167337/1000000)⟩, ⟨247, true, (206219/1000000)⟩, ⟨256, true, (31607/250000)⟩, ⟨237, true, (29641/200000)⟩, ⟨248, true, (114767/1000000)⟩, ⟨389, false, (18900781261/27500000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (1724531037/3437500000)⟩, ⟨289, false, (5743189381/6875000000)⟩, ⟨129, false, (629178210873/1100000000000)⟩, ⟨128, false, (5083934969/6250000000)⟩, ⟨258, false, (378763439841/500000000000)⟩, ⟨125, false, (20645771637/25000000000)⟩, ⟨249, false, (10649824243/12500000000)⟩, ⟨124, false, (5443245371/6250000000)⟩, ⟨245, false, (67949375909/100000000000)⟩, ⟨18, false, (36661/50000)⟩, ⟨14, false, (36661/50000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (181790472973/220000000000)⟩, ⟨35, false, (86671/100000)⟩, ⟨29, false, (3096001193301/5500000000000)⟩, ⟨28, false, (3100700139201/5500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (510786070349/2200000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 41, 47, 48, 53, 57, 60, 61, 62, 63, 64, 66, 67, 68, 69, 73, 74, 75, 78, 82, 85, 86, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112, 113, 114, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 127, 128, 129, 130, 131, 132] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 126, [91, 34, 58, 88, 10], ⟨236, true, (1901/20000)⟩⟩, ⟨.polynomial 127, [28, 35, 57, 89, 11], ⟨246, true, (42287/200000)⟩⟩, ⟨.polynomial 96, [90, 35, 28, 36, 12], ⟨268, true, (113389/500000)⟩⟩, ⟨.polynomial 8, [30, 85, 62, 52, 73], ⟨148, true, (125167/1000000)⟩⟩, ⟨.polynomial 9, [32, 83, 56, 11, 52], ⟨59, true, (6623/50000)⟩⟩, ⟨.polynomial 99, [33, 42, 7, 90, 48], ⟨57, true, (8543/50000)⟩⟩, ⟨.polynomial 11, [33, 85, 14, 55, 73], ⟨149, true, (150247/1000000)⟩⟩, ⟨.polynomial 13, [33, 86, 15, 87, 74], ⟨189, true, (94323/500000)⟩⟩]
def state36 : List Endpoint := [⟨189, true, (94323/500000)⟩, ⟨149, true, (150247/1000000)⟩, ⟨57, true, (8543/50000)⟩, ⟨59, true, (6623/50000)⟩, ⟨148, true, (125167/1000000)⟩, ⟨268, true, (113389/500000)⟩, ⟨246, true, (42287/200000)⟩, ⟨236, true, (1901/20000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 128, [30, 52, 102, 41, 48], ⟨78, true, (150799/1000000)⟩⟩, ⟨.polynomial 101, [31, 87, 0, 44, 18], ⟨17, true, (115191/500000)⟩⟩, ⟨.polynomial 129, [66, 88, 45, 54, 19], ⟨147, true, (153511/1000000)⟩⟩, ⟨.polynomial 130, [100, 61, 46, 47, 41], ⟨157, true, (177809/1000000)⟩⟩, ⟨.polynomial 131, [1, 54, 59, 62, 24], ⟨479, true, (20043/125000)⟩⟩, ⟨.polynomial 132, [34, 57, 4, 72, 22], ⟨48, true, (155391/1000000)⟩⟩, ⟨.polynomial 15, [104, 10, 40, 100, 75], ⟨248, true, (117631/1000000)⟩⟩, ⟨.polynomial 16, [0, 95, 41, 97, 81], ⟨148, true, (15979/125000)⟩⟩]
def state37 : List Endpoint := [⟨148, true, (15979/125000)⟩, ⟨248, true, (117631/1000000)⟩, ⟨48, true, (155391/1000000)⟩, ⟨479, true, (20043/125000)⟩, ⟨157, true, (177809/1000000)⟩, ⟨147, true, (153511/1000000)⟩, ⟨17, true, (115191/500000)⟩, ⟨78, true, (150799/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 133, [102, 19, 55, 98, 67], ⟨358, true, (183119/1000000)⟩⟩, ⟨.polynomial 18, [70, 111, 102, 41, 106, 37, 90], ⟨237, true, (156677/1000000)⟩⟩, ⟨.polynomial 19, [53, 4, 96, 42, 44, 112, 27], ⟨14, true, (458627/1000000)⟩⟩, ⟨.polynomial 20, [46, 111, 3, 115, 4, 20, 84], ⟨46, true, (57491/500000)⟩⟩, ⟨.polynomial 134, [70, 116, 75, 21, 28, 113, 30], ⟨69, true, (15667/100000)⟩⟩, ⟨.polynomial 21, [5, 43, 47, 115, 6, 11, 90], ⟨78, true, (30819/200000)⟩⟩, ⟨.polynomial 104, [104, 40, 5, 116, 108, 16, 63], ⟨345, true, (217307/1000000)⟩⟩, ⟨.polynomial 105, [36, 115, 111, 77, 80, 39, 100], ⟨156, true, (242193/1000000)⟩⟩]
def state38 : List Endpoint := [⟨156, true, (242193/1000000)⟩, ⟨345, true, (217307/1000000)⟩, ⟨78, true, (30819/200000)⟩, ⟨69, true, (15667/100000)⟩, ⟨46, true, (57491/500000)⟩, ⟨14, true, (458627/1000000)⟩, ⟨237, true, (156677/1000000)⟩, ⟨358, true, (183119/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 22, [112, 2, 58, 40, 59, 116, 101], ⟨167, true, (167937/1000000)⟩⟩, ⟨.polynomial 23, [113, 40, 112, 41, 33, 117, 102], ⟨169, true, (1677/8000)⟩⟩, ⟨.polynomial 28, [54, 113, 33, 122, 21, 25, 100], ⟨256, true, (16299/125000)⟩⟩, ⟨.polynomial 107, [106, 83, 20, 116, 108, 62, 57], ⟨145, true, (93027/500000)⟩⟩, ⟨.polynomial 29, [54, 111, 20, 10, 36, 60, 91], ⟨137, true, (99797/500000)⟩⟩, ⟨.polynomial 135, [52, 18, 118, 10, 51, 1, 98], ⟨57, true, (183207/1000000)⟩⟩, ⟨.polynomial 111, [18, 75, 108, 35, 110, 77, 68], ⟨578, true, (71559/500000)⟩⟩, ⟨.polynomial 136, [109, 35, 23, 78, 81, 76, 69], ⟨789, true, (2247/15625)⟩⟩]
def state39 : List Endpoint := [⟨789, true, (2247/15625)⟩, ⟨578, true, (71559/500000)⟩, ⟨57, true, (183207/1000000)⟩, ⟨137, true, (99797/500000)⟩, ⟨145, true, (93027/500000)⟩, ⟨256, true, (16299/125000)⟩, ⟨169, true, (1677/8000)⟩, ⟨167, true, (167937/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨789, true, (2247/15625)⟩, ⟨578, true, (71559/500000)⟩, ⟨57, true, (183207/1000000)⟩, ⟨137, true, (99797/500000)⟩, ⟨145, true, (93027/500000)⟩, ⟨256, true, (16299/125000)⟩, ⟨169, true, (1677/8000)⟩, ⟨167, true, (167937/1000000)⟩, ⟨156, true, (242193/1000000)⟩, ⟨345, true, (217307/1000000)⟩, ⟨69, true, (15667/100000)⟩, ⟨46, true, (57491/500000)⟩, ⟨237, true, (156677/1000000)⟩, ⟨148, true, (15979/125000)⟩, ⟨248, true, (117631/1000000)⟩, ⟨48, true, (155391/1000000)⟩, ⟨479, true, (20043/125000)⟩, ⟨147, true, (153511/1000000)⟩, ⟨17, true, (115191/500000)⟩, ⟨189, true, (94323/500000)⟩, ⟨268, true, (113389/500000)⟩, ⟨246, true, (42287/200000)⟩, ⟨236, true, (1901/20000)⟩, ⟨234, true, (122477/1000000)⟩, ⟨56, true, (46827/250000)⟩, ⟨138, true, (449723/1000000)⟩, ⟨359, true, (3129/10000)⟩, ⟨129, true, (371549/1000000)⟩, ⟨127, false, (115487/250000)⟩, ⟨168, false, (258373/500000)⟩, ⟨125, true, (440467/1000000)⟩, ⟨245, true, (226019/500000)⟩, ⟨38, true, (377629/1000000)⟩, ⟨37, true, (327881/1000000)⟩, ⟨13, true, (3789/12500)⟩, ⟨678, false, (49651/250000)⟩, ⟨128, true, (149517/200000)⟩, ⟨35, true, (355139/500000)⟩, ⟨457, true, (152819/1000000)⟩, ⟨147, false, (149549/500000)⟩, ⟨378, true, (182087/1000000)⟩, ⟨278, true, (129241/500000)⟩, ⟨267, true, (13497/125000)⟩, ⟨127, true, (363697/1000000)⟩, ⟨579, true, (1269/10000)⟩, ⟨567, true, (27607/250000)⟩, ⟨478, true, (1223/12500)⟩, ⟨367, true, (141881/1000000)⟩, ⟨467, true, (112129/1000000)⟩, ⟨389, false, (18900781261/27500000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (1724531037/3437500000)⟩, ⟨289, false, (5743189381/6875000000)⟩, ⟨129, false, (629178210873/1100000000000)⟩, ⟨128, false, (5083934969/6250000000)⟩, ⟨249, false, (10649824243/12500000000)⟩, ⟨124, false, (5443245371/6250000000)⟩, ⟨245, false, (67949375909/100000000000)⟩, ⟨18, false, (36661/50000)⟩, ⟨14, false, (36661/50000)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (86671/100000)⟩, ⟨29, false, (3096001193301/5500000000000)⟩, ⟨28, false, (3100700139201/5500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (510786070349/2200000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 16, 17, 18, 19, 21, 22, 24, 29, 30, 31, 32, 34, 38, 39, 40, 42, 43, 45, 46, 49, 50, 51, 57, 58, 60, 61, 63, 64, 65, 66, 67, 68, 69, 76, 78, 79, 92, 93, 94, 95, 96, 97, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 124, 125, 126, 127, 128] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 137, [34, 46, 25, 79, 32, 17, 58], ⟨347, true, (22069/125000)⟩⟩, ⟨.polynomial 112, [37, 45, 20, 76, 28, 2, 53], ⟨157, true, (9911/50000)⟩⟩, ⟨.polynomial 113, [11, 66, 70, 5, 74, 0, 41], ⟨358, true, (95631/500000)⟩⟩, ⟨.polynomial 114, [24, 67, 51, 39, 45, 16, 32], ⟨247, true, (113491/500000)⟩⟩, ⟨.polynomial 38, [17, 46, 40, 52, 18, 11, 60], ⟨678, true, (6739/50000)⟩⟩, ⟨.polynomial 39, [73, 52, 2, 53, 77, 50, 40], ⟨345, true, (56533/250000)⟩⟩, ⟨.polynomial 115, [37, 70, 10, 47, 36, 52, 62], ⟨578, true, (38243/250000)⟩⟩, ⟨.polynomial 42, [88, 84, 27], ⟨28, true, (206389/500000)⟩⟩]
def state40 : List Endpoint := [⟨28, true, (206389/500000)⟩, ⟨578, true, (38243/250000)⟩, ⟨345, true, (56533/250000)⟩, ⟨678, true, (6739/50000)⟩, ⟨247, true, (113491/500000)⟩, ⟨358, true, (95631/500000)⟩, ⟨157, true, (9911/50000)⟩, ⟨347, true, (22069/125000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 118, [20, 83, 79], ⟨235, true, (342677/1000000)⟩⟩, ⟨.polynomial 138, [31, 83, 79], ⟨123, true, (5621/20000)⟩⟩, ⟨.polynomial 139, [6, 53, 27], ⟨124, true, (74419/100000)⟩⟩, ⟨.polynomial 54, [16, 85, 19], ⟨125, true, (93117/200000)⟩⟩, ⟨.polynomial 55, [86, 54, 19], ⟨127, true, (368913/1000000)⟩⟩, ⟨.polynomial 56, [87, 86, 19], ⟨129, true, (633/1600)⟩⟩, ⟨.polynomial 57, [1, 68, 78], ⟨278, false, (351517/1000000)⟩⟩, ⟨.polynomial 140, [14, 18, 32], ⟨134, true, (529657/1000000)⟩⟩]
def state41 : List Endpoint := [⟨134, true, (529657/1000000)⟩, ⟨278, false, (351517/1000000)⟩, ⟨129, true, (633/1600)⟩, ⟨127, true, (368913/1000000)⟩, ⟨125, true, (93117/200000)⟩, ⟨124, true, (74419/100000)⟩, ⟨123, true, (5621/20000)⟩, ⟨235, true, (342677/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 59, [15, 85, 32], ⟨349, true, (53737/125000)⟩⟩, ⟨.polynomial 60, [20, 57, 81], ⟨138, true, (474681/1000000)⟩⟩, ⟨.polynomial 61, [58, 87, 18], ⟨389, true, (83779/200000)⟩⟩, ⟨.polynomial 141, [64, 12, 14], ⟨568, true, (19909/50000)⟩⟩, ⟨.polynomial 63, [27, 84, 15], ⟨168, true, (395717/1000000)⟩⟩, ⟨.polynomial 65, [7, 49], ⟨179, true, (8679/40000)⟩⟩, ⟨.polynomial 122, [26], ⟨134, false, (406973/500000)⟩⟩, ⟨.polynomial 66, [17], ⟨135, false, (193467/250000)⟩⟩]
def state42 : List Endpoint := [⟨135, false, (193467/250000)⟩, ⟨134, false, (406973/500000)⟩, ⟨179, true, (8679/40000)⟩, ⟨168, true, (395717/1000000)⟩, ⟨568, true, (19909/50000)⟩, ⟨389, true, (83779/200000)⟩, ⟨138, true, (474681/1000000)⟩, ⟨349, true, (53737/125000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [87, 44, 101, 105, 103, 20, 70], ⟨467, true, (1159/10000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [87, 98, 35, 106, 62, 16, 51], ⟨356, true, (386839/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [87, 0, 50, 106, 41, 98, 94], ⟨468, true, (60423/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [88, 98, 29, 60, 42, 99, 95], ⟨478, true, (49847/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [88, 66, 30, 107, 105, 1, 8], ⟨678, true, (70763/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,8, false⟩, [88, 46, 47, 108, 21, 43, 65], ⟨278, true, (129663/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [89, 47, 48, 109, 62, 102, 12], ⟨378, true, (201003/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,1, true⟩, [87, 48, 18, 27, 87], ⟨147, false, (11001/40000)⟩⟩]
def state43 : List Endpoint := [⟨147, false, (11001/40000)⟩, ⟨378, true, (201003/1000000)⟩, ⟨278, true, (129663/500000)⟩, ⟨678, true, (70763/500000)⟩, ⟨478, true, (49847/500000)⟩, ⟨468, true, (60423/500000)⟩, ⟨356, true, (386839/1000000)⟩, ⟨467, true, (1159/10000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨147, false, (11001/40000)⟩, ⟨378, true, (201003/1000000)⟩, ⟨278, true, (129663/500000)⟩, ⟨678, true, (70763/500000)⟩, ⟨478, true, (49847/500000)⟩, ⟨468, true, (60423/500000)⟩, ⟨467, true, (1159/10000)⟩, ⟨135, false, (193467/250000)⟩, ⟨134, false, (406973/500000)⟩, ⟨179, true, (8679/40000)⟩, ⟨168, true, (395717/1000000)⟩, ⟨389, true, (83779/200000)⟩, ⟨138, true, (474681/1000000)⟩, ⟨349, true, (53737/125000)⟩, ⟨134, true, (529657/1000000)⟩, ⟨278, false, (351517/1000000)⟩, ⟨129, true, (633/1600)⟩, ⟨127, true, (368913/1000000)⟩, ⟨125, true, (93117/200000)⟩, ⟨124, true, (74419/100000)⟩, ⟨123, true, (5621/20000)⟩, ⟨235, true, (342677/1000000)⟩, ⟨247, true, (113491/500000)⟩, ⟨347, true, (22069/125000)⟩, ⟨789, true, (2247/15625)⟩, ⟨137, true, (99797/500000)⟩, ⟨145, true, (93027/500000)⟩, ⟨256, true, (16299/125000)⟩, ⟨167, true, (167937/1000000)⟩, ⟨46, true, (57491/500000)⟩, ⟨237, true, (156677/1000000)⟩, ⟨248, true, (117631/1000000)⟩, ⟨147, true, (153511/1000000)⟩, ⟨189, true, (94323/500000)⟩, ⟨234, true, (122477/1000000)⟩, ⟨359, true, (3129/10000)⟩, ⟨127, false, (115487/250000)⟩, ⟨128, true, (149517/200000)⟩, ⟨267, true, (13497/125000)⟩, ⟨389, false, (18900781261/27500000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (1724531037/3437500000)⟩, ⟨289, false, (5743189381/6875000000)⟩, ⟨129, false, (629178210873/1100000000000)⟩, ⟨128, false, (5083934969/6250000000)⟩, ⟨249, false, (10649824243/12500000000)⟩, ⟨124, false, (5443245371/6250000000)⟩, ⟨245, false, (67949375909/100000000000)⟩, ⟨45, false, (69/100)⟩, ⟨28, false, (3100700139201/5500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (510786070349/2200000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 28, 31, 32, 35, 36, 37, 39, 43, 44, 46, 49, 51, 55, 58, 60, 68, 74, 81, 82, 83, 84, 85, 86, 87, 88, 89, 92, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 2,3, false⟩, [36, 28, 38, 60, 20, 30], ⟨236, true, (19447/200000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,4, false⟩, [37, 29, 39, 61, 20, 23], ⟨246, true, (219643/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,8, false⟩, [38, 30, 40, 62, 39, 4], ⟨268, true, (56737/250000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,1, true⟩, [39, 31, 41, 63, 49, 3], ⟨146, false, (68423/125000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 7,8, false⟩, [40, 32, 42, 64, 19, 54], ⟨678, false, (11053/62500)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 2,8, true⟩, [49, 15, 2, 65, 49], ⟨268, false, (324713/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 5,1, false⟩, [50, 16, 3, 66, 24, 58], ⟨156, true, (126521/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 1,8, false⟩, [51, 17, 4, 67, 51], ⟨168, false, (246741/500000)⟩⟩]
def state44 : List Endpoint := [⟨168, false, (246741/500000)⟩, ⟨156, true, (126521/500000)⟩, ⟨268, false, (324713/1000000)⟩, ⟨678, false, (11053/62500)⟩, ⟨146, false, (68423/125000)⟩, ⟨268, true, (56737/250000)⟩, ⟨246, true, (219643/1000000)⟩, ⟨236, true, (19447/200000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(2,8,1), 6, 1,9, true⟩, [52, 18, 5, 68, 24, 41], ⟨169, true, (214031/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 2,4, true⟩, [53, 59, 11, 26, 55, 40], ⟨247, false, (80753/250000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 2,1, false⟩, [54, 60, 12, 27, 54], ⟨127, false, (28819/62500)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [54, 2, 70, 71, 45, 25, 24], ⟨346, true, (47733/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [55, 3, 71, 72, 74, 24, 23], ⟨368, true, (104023/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [21, 45, 38, 36, 48, 66, 64], ⟨579, true, (134473/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,1, true⟩, [53, 38, 69, 15, 34, 51, 30], ⟨127, true, (75537/200000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,6, true⟩, [54, 39, 70, 16, 14, 12, 74], ⟨267, true, (11201/100000)⟩⟩]
def state45 : List Endpoint := [⟨267, true, (11201/100000)⟩, ⟨127, true, (75537/200000)⟩, ⟨579, true, (134473/1000000)⟩, ⟨368, true, (104023/500000)⟩, ⟨346, true, (47733/200000)⟩, ⟨127, false, (28819/62500)⟩, ⟨247, false, (80753/250000)⟩, ⟨169, true, (214031/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(3,8,9), 7, 1,6, false⟩, [55, 40, 71, 17, 72, 26, 7], ⟨167, true, (169357/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,8, false⟩, [13, 0, 23, 49, 48, 54, 14], ⟨278, true, (281671/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,8, false⟩, [14, 1, 24, 50, 76, 30, 5], ⟨378, true, (206079/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 2,6, false⟩, [11, 22, 69, 2, 79, 13], ⟨267, false, (143723/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 2,9, false⟩, [12, 23, 70, 3, 36, 79, 62], ⟨279, false, (307377/1000000)⟩⟩, ⟨.polynomial 0, [5, 24], ⟨128, true, (380193/500000)⟩⟩, ⟨.polynomial 70, [89, 51, 20], ⟨24, true, (3421/8000)⟩⟩, ⟨.polynomial 72, [90, 87, 7], ⟨27, true, (29801/100000)⟩⟩]
def state46 : List Endpoint := [⟨27, true, (29801/100000)⟩, ⟨24, true, (3421/8000)⟩, ⟨128, true, (380193/500000)⟩, ⟨279, false, (307377/1000000)⟩, ⟨267, false, (143723/1000000)⟩, ⟨378, true, (206079/1000000)⟩, ⟨278, true, (281671/1000000)⟩, ⟨167, true, (169357/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨27, true, (29801/100000)⟩, ⟨24, true, (3421/8000)⟩, ⟨128, true, (380193/500000)⟩, ⟨279, false, (307377/1000000)⟩, ⟨267, false, (143723/1000000)⟩, ⟨378, true, (206079/1000000)⟩, ⟨278, true, (281671/1000000)⟩, ⟨267, true, (11201/100000)⟩, ⟨127, true, (75537/200000)⟩, ⟨579, true, (134473/1000000)⟩, ⟨346, true, (47733/200000)⟩, ⟨127, false, (28819/62500)⟩, ⟨247, false, (80753/250000)⟩, ⟨169, true, (214031/1000000)⟩, ⟨168, false, (246741/500000)⟩, ⟨156, true, (126521/500000)⟩, ⟨678, false, (11053/62500)⟩, ⟨146, false, (68423/125000)⟩, ⟨268, true, (56737/250000)⟩, ⟨236, true, (19447/200000)⟩, ⟨678, true, (70763/500000)⟩, ⟨478, true, (49847/500000)⟩, ⟨468, true, (60423/500000)⟩, ⟨467, true, (1159/10000)⟩, ⟨135, false, (193467/250000)⟩, ⟨179, true, (8679/40000)⟩, ⟨235, true, (342677/1000000)⟩, ⟨247, true, (113491/500000)⟩, ⟨137, true, (99797/500000)⟩, ⟨145, true, (93027/500000)⟩, ⟨256, true, (16299/125000)⟩, ⟨46, true, (57491/500000)⟩, ⟨237, true, (156677/1000000)⟩, ⟨248, true, (117631/1000000)⟩, ⟨147, true, (153511/1000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (1724531037/3437500000)⟩, ⟨128, false, (5083934969/6250000000)⟩, ⟨249, false, (10649824243/12500000000)⟩, ⟨124, false, (5443245371/6250000000)⟩, ⟨245, false, (67949375909/100000000000)⟩, ⟨45, false, (69/100)⟩, ⟨28, false, (3100700139201/5500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 13, 14, 15, 16, 17, 19, 20, 21, 23, 27, 28, 29, 30, 31, 33, 45, 46, 49, 50, 51, 53, 54, 55, 56, 64, 65, 68, 69, 70, 71, 72, 73, 74, 75, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.polynomial 73, [57, 54, 18], ⟨28, true, (103237/250000)⟩⟩, ⟨.polynomial 74, [57, 32, 11], ⟨34, true, (446647/1000000)⟩⟩, ⟨.polynomial 142, [21, 53, 49], ⟨123, true, (56647/200000)⟩⟩, ⟨.polynomial 143, [30, 11, 37], ⟨124, true, (379089/500000)⟩⟩, ⟨.polynomial 85, [34, 55, 19], ⟨125, true, (238217/500000)⟩⟩, ⟨.polynomial 123, [16, 56, 12], ⟨167, false, (128047/500000)⟩⟩, ⟨.polynomial 86, [43, 12, 49], ⟨127, false, (438759/1000000)⟩⟩, ⟨.polynomial 86, [44, 15, 50], ⟨278, false, (68549/200000)⟩⟩]
def state47 : List Endpoint := [⟨278, false, (68549/200000)⟩, ⟨127, false, (438759/1000000)⟩, ⟨167, false, (128047/500000)⟩, ⟨125, true, (238217/500000)⟩, ⟨124, true, (379089/500000)⟩, ⟨123, true, (56647/200000)⟩, ⟨34, true, (446647/1000000)⟩, ⟨28, true, (103237/250000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 87, [59, 58, 21], ⟨129, true, (400031/1000000)⟩⟩, ⟨.polynomial 89, [57, 55, 18], ⟨359, true, (320473/1000000)⟩⟩, ⟨.polynomial 90, [38, 15, 53], ⟨138, true, (498673/1000000)⟩⟩, ⟨.polynomial 126, [8, 18, 43, 62, 4], ⟨236, true, (26379/250000)⟩⟩, ⟨.polynomial 96, [63, 18, 14, 19, 5], ⟨268, true, (12691/50000)⟩⟩, ⟨.polynomial 8, [9, 58, 46, 42, 53], ⟨148, true, (67989/500000)⟩⟩, ⟨.polynomial 144, [9, 0, 16, 43, 53], ⟨158, true, (236827/1000000)⟩⟩, ⟨.polynomial 145, [22, 37, 2, 38, 31], ⟨246, true, (60721/250000)⟩⟩]
def state48 : List Endpoint := [⟨246, true, (60721/250000)⟩, ⟨158, true, (236827/1000000)⟩, ⟨148, true, (67989/500000)⟩, ⟨268, true, (12691/50000)⟩, ⟨236, true, (26379/250000)⟩, ⟨138, true, (498673/1000000)⟩, ⟨359, true, (320473/1000000)⟩, ⟨129, true, (400031/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 128, [16, 37, 71, 22, 28], ⟨78, true, (86537/500000)⟩⟩, ⟨.polynomial 146, [49, 42, 25, 63, 20], ⟨137, true, (224869/1000000)⟩⟩, ⟨.polynomial 147, [26, 41, 25, 52, 12], ⟨247, true, (23807/100000)⟩⟩, ⟨.polynomial 129, [0, 62, 27, 40, 11], ⟨147, true, (87227/500000)⟩⟩, ⟨.polynomial 102, [19, 63, 3, 22, 12], ⟨18, true, (31001/62500)⟩⟩, ⟨.polynomial 15, [74, 7, 23, 70, 56], ⟨248, true, (60407/500000)⟩⟩, ⟨.polynomial 148, [0, 42, 9, 43, 14], ⟨468, true, (61857/500000)⟩⟩, ⟨.polynomial 149, [72, 8, 12, 68, 59], ⟨148, true, (17043/125000)⟩⟩]
def state49 : List Endpoint := [⟨148, true, (17043/125000)⟩, ⟨468, true, (61857/500000)⟩, ⟨248, true, (60407/500000)⟩, ⟨18, true, (31001/62500)⟩, ⟨147, true, (87227/500000)⟩, ⟨247, true, (23807/100000)⟩, ⟨137, true, (224869/1000000)⟩, ⟨78, true, (86537/500000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨148, true, (17043/125000)⟩, ⟨468, true, (61857/500000)⟩, ⟨248, true, (60407/500000)⟩, ⟨18, true, (31001/62500)⟩, ⟨147, true, (87227/500000)⟩, ⟨137, true, (224869/1000000)⟩, ⟨78, true, (86537/500000)⟩, ⟨246, true, (60721/250000)⟩, ⟨268, true, (12691/50000)⟩, ⟨236, true, (26379/250000)⟩, ⟨359, true, (320473/1000000)⟩, ⟨129, true, (400031/1000000)⟩, ⟨278, false, (68549/200000)⟩, ⟨34, true, (446647/1000000)⟩, ⟨24, true, (3421/8000)⟩, ⟨128, true, (380193/500000)⟩, ⟨267, false, (143723/1000000)⟩, ⟨267, true, (11201/100000)⟩, ⟨127, true, (75537/200000)⟩, ⟨168, false, (246741/500000)⟩, ⟨146, false, (68423/125000)⟩, ⟨478, true, (49847/500000)⟩, ⟨467, true, (1159/10000)⟩, ⟨135, false, (193467/250000)⟩, ⟨179, true, (8679/40000)⟩, ⟨235, true, (342677/1000000)⟩, ⟨128, false, (5083934969/6250000000)⟩, ⟨249, false, (10649824243/12500000000)⟩, ⟨124, false, (5443245371/6250000000)⟩, ⟨45, false, (69/100)⟩, ⟨28, false, (3100700139201/5500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 6, 7, 8, 11, 12, 14, 15, 16, 22, 25, 26, 28, 31, 32, 38, 41, 45, 47, 48, 49, 50, 61, 62, 63, 65, 66, 67, 68, 70, 72, 74, 75, 76, 78, 79, 81] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.polynomial 18, [25, 39, 34, 14, 37, 13, 29], ⟨237, true, (164023/1000000)⟩⟩, ⟨.polynomial 22, [37, 7, 18, 4, 19, 39, 31], ⟨167, true, (47351/250000)⟩⟩, ⟨.polynomial 150, [7, 37, 26, 11, 35, 38, 18], ⟨139, true, (18249/50000)⟩⟩, ⟨.polynomial 151, [35, 2, 0, 40, 13, 21, 26], ⟨279, true, (219979/1000000)⟩⟩, ⟨.polynomial 152, [2, 6, 26, 19, 8, 12, 16], ⟨146, true, (453081/1000000)⟩⟩, ⟨.polynomial 153, [0, 1, 27, 16, 9, 40, 32], ⟨167, true, (47611/250000)⟩⟩, ⟨.polynomial 110, [24, 7, 37, 13, 21, 28, 26], ⟨278, true, (143813/500000)⟩⟩, ⟨.polynomial 114, [14, 38, 29, 22, 24, 7, 26], ⟨247, true, (51061/200000)⟩⟩]
def state50 : List Endpoint := [⟨247, true, (51061/200000)⟩, ⟨278, true, (143813/500000)⟩, ⟨167, true, (47611/250000)⟩, ⟨146, true, (453081/1000000)⟩, ⟨279, true, (219979/1000000)⟩, ⟨139, true, (18249/50000)⟩, ⟨167, true, (47351/250000)⟩, ⟨237, true, (164023/1000000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨247, true, (51061/200000)⟩, ⟨278, true, (143813/500000)⟩, ⟨167, true, (47611/250000)⟩, ⟨147, true, (87227/500000)⟩, ⟨268, true, (12691/50000)⟩, ⟨267, true, (11201/100000)⟩, ⟨478, true, (49847/500000)⟩, ⟨128, false, (5083934969/6250000000)⟩, ⟨124, false, (5443245371/6250000000)⟩, ⟨28, false, (3100700139201/5500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 12, 16, 25, 29, 34, 36, 38, 39, 44, 46, 47, 48] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.polynomial 55, [11, 5, 2], ⟨127, true, (197727/500000)⟩⟩, ⟨.polynomial 57, [8, 2, 11], ⟨127, false, (108201/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [11, 6, 14, 16, 15, 2, 8], ⟨467, true, (60439/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,4, true⟩, [11, 6, 2, 3, 11], ⟨247, false, (75253/250000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,7, true⟩, [2, 6, 9, 15, 0, 7], ⟨467, false, (113281/1000000)⟩⟩]
def state51 : List Endpoint := [⟨467, false, (113281/1000000)⟩, ⟨247, false, (75253/250000)⟩, ⟨467, true, (60439/500000)⟩, ⟨127, false, (108201/250000)⟩, ⟨127, true, (197727/500000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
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
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds true (Bracket.eval W (1,7,8))) : False := by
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
  have hkept13 := retain_endpoints hstate12 retainChecked13
  have hstate13 := replayWithCorners_sound hs hx hr hkept13 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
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
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hkept40 := retain_endpoints hstate39 retainChecked40
  have hstate40 := replayWithCorners_sound hs hx hr hkept40 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hkept44 := retain_endpoints hstate43 retainChecked44
  have hstate44 := replayWithCorners_sound hs hx hr hkept44 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hkept47 := retain_endpoints hstate46 retainChecked47
  have hstate47 := replayWithCorners_sound hs hx hr hkept47 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hkept50 := retain_endpoints hstate49 retainChecked50
  have hstate50 := replayWithCorners_sound hs hx hr hkept50 checked50
  have hkept51 := retain_endpoints hstate50 retainChecked51
  have hstate51 := replayWithCorners_sound hs hx hr hkept51 checked51
  exact false_of_endpoints (index := areaIndex (4,6,7))
    (l := 2) (u := 0) (low := (60439/500000)) (high := (113281/1000000))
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
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds true (Bracket.eval W (1,7,8))) : False := by
  have hbox := BoundsRpppmm.bounds_hold p hc  hEHQ hACP hAPR hBHP hBPS
  exact Stage0.excluded p hc hbox hEHQ hACP hAPR hBHP hBPS hCFQ hCQS hHQR

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowx.Rpppmmppp
