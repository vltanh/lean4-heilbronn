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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABEFgoodBoundsRppmpmppp

/-! The scalar contradiction of the AB/EF route Rppmpmpppm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionGood.Rppmpmpppm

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

def facts : List SFact := [Bracket.fact (2,5,6) true, Bracket.fact (2,5,7) false, Bracket.fact (0,4,7) true, Bracket.fact (7,9,4) false, Bracket.fact (6,9,3) false, Bracket.fact (6,8,2) false, Bracket.fact (7,0,8) true, Bracket.fact (6,8,9) true, Bracket.fact (1,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,7,9) true, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) false] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRppmpmppp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) true :: Bracket.fact (1,7,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppp.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-190298598677/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppp.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-26599409067/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppp.Stage1.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-5826705081/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppp.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-165159134973/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,1,7) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppp.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((494282410529/11000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,7,8) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppp.Stage1.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((11056317289/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,7,9) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppp.Stage1.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-75221786141/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (3,5,6) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppp.Stage1.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-38628271247/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (4,1,6) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppp.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-196989600441/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (4,6,9) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppp.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-869125214937/5500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (5,6,8) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppp.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((31224143241/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (5,7,8) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    apply Bracket.fact_intro (1,6,8) true
    have hl := p.domain.abs_clearance (a := 1) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppp.Stage1.terminalBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((-5964294263/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppp.Stage1.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-98002723469/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (6,8,9) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  let tb17 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (6,8,2) false) :: (Bracket.fact (7,0,8) true) :: tb13
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨3, .hull 5, .central true, .hull 4, false, true⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht13 (by rfl)
  have hf17 : SFact.Holds W (Bracket.fact (0,4,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 4) (V 0) (V 1) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 4) (j := 0) (k := 1) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.1
      rw [← sarea_cycle (V 4) (V 0) (V 1)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 4 0 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,7)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (2,4,7)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (0,4,7) true
    change 0 < sarea (W 0) (W 4) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb18 := (Bracket.fact (0,4,7) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (2,5,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 1) (V 5) (V 0) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 1) (j := 5) (k := 0) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.1
      rw [sarea_cycle (V 0) (V 1) (V 5)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 5 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,0,7)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (0,2,7)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (2,5,7) false
    exact h
  let tb19 := (Bracket.fact (2,5,7) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (2,5,6) true) := by
    have hout : ¬ InTriangle (W 6) (V 5) (V 1) (V 4) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 5 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 5) (j := 1) (k := 4) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.2.1
      rw [← sarea_cycle (V 5) (V 1) (V 4)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 2 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,4,6)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (4,5,6)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (2,5,6) true
    change 0 < sarea (W 2) (W 5) (W 6)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb20 := (Bracket.fact (2,5,6) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  exact ht20

def seeds : List Endpoint := [⟨158, false, (164372971247/250000000000)⟩, ⟨489, false, (97427609931/200000000000)⟩, ⟨139, false, (4840125917/8000000000)⟩, ⟨138, false, (69/100)⟩, ⟨356, false, (605503/1000000)⟩, ⟨135, false, (412553/500000)⟩, ⟨134, false, (13149103953/15625000000)⟩, ⟨128, false, (9129332585201/11000000000000)⟩, ⟨127, false, (31098511387/50000000000)⟩, ⟨259, false, (139671/200000)⟩, ⟨249, false, (873249/1000000)⟩, ⟨124, false, (861566765497/1000000000000)⟩, ⟨245, false, (328983325929/500000000000)⟩, ⟨239, false, (139671/200000)⟩, ⟨236, false, (54971293167/200000000000)⟩, ⟨235, false, (139671/200000)⟩, ⟨58, false, (390288282333/500000000000)⟩, ⟨15, false, (151348781027/250000000000)⟩, ⟨14, false, (366859/500000)⟩, ⟨45, false, (2558492253/3906250000)⟩, ⟨39, false, (773207771341/1000000000000)⟩, ⟨38, false, (2990626471309/5500000000000)⟩, ⟨13, false, (151348781027/250000000000)⟩, ⟨35, false, (412553/500000)⟩, ⟨34, false, (374817083537/500000000000)⟩, ⟨28, false, (5326035051149/11000000000000)⟩, ⟨27, false, (234651711633/500000000000)⟩, ⟨25, false, (626640125521/1000000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨568, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (186550575237/1000000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (155339775757/1000000000000)⟩, ⟨138, true, (32887689189/125000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (541610239047/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (67179100833/125000000000)⟩, ⟨345, true, (87447/500000)⟩, ⟨279, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨128, true, (175601375283/500000000000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨89, true, (2691679283477/11000000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (2040306551037/5500000000000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (5855982397/15625000000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hbox : BoundsRppmpmppp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (164372971247/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppp.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((164372971247/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,8,9) false (97427609931/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppp.Stage1.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((97427609931/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (4840125917/8000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppp.Stage1.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((4840125917/8000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,6) true (605503/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppp.Stage1.terminalBox 3 5 6 true
              [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2])] ((605503/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (412553/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppp.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((412553/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (13149103953/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppp.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((13149103953/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (9129332585201/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppp.Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((9129332585201/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,7) false (31098511387/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppp.Stage1.terminalBox 2 1 7 false
              [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5])] ((31098511387/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (139671/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppp.Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((139671/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (873249/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppp.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((873249/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (861566765497/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppp.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((861566765497/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (328983325929/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppp.Stage1.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((328983325929/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (139671/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppp.Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((139671/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,6) true (54971293167/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppp.Stage1.terminalBox 2 3 6 true
              [(1,[2, 7]), (-1,[1, 7])] ((54971293167/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (139671/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppp.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((139671/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (390288282333/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppp.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((390288282333/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (151348781027/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppp.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((151348781027/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (366859/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppp.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((366859/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (2558492253/3906250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppp.Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((2558492253/3906250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (773207771341/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppp.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((773207771341/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (2990626471309/5500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppp.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((2990626471309/5500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (151348781027/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppp.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((151348781027/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (412553/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppp.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((412553/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (374817083537/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppp.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((374817083537/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (5326035051149/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppp.Stage1.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((5326035051149/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,7) true (234651711633/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppp.Stage1.terminalBox 0 2 7 true
              [(1,[1, 9]), (-1,[0, 1]), (1,[0, 8])] ((234651711633/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (626640125521/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppp.Stage1.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((626640125521/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,6) true (186550575237/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppp.Stage1.terminalBox 5 1 6 false
              [(1,[4, 7]), (1,[5, 6]), (-1,[4, 5]), (-1,[6])] ((-186550575237/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (155339775757/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppp.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-155339775757/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,1,8) false (32887689189/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppp.Stage1.terminalBox 3 1 8 true
              [(-1,[2, 11]), (-1,[5, 10]), (1,[2, 5])] ((-32887689189/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (541610239047/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppp.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-541610239047/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (67179100833/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppp.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-67179100833/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (87447/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppp.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-87447/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,8) false (175601375283/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppp.Stage1.terminalBox 2 1 8 true
              [(-1,[1, 11]), (-1,[5, 10]), (1,[1, 5])] ((-175601375283/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,8,9) true (2691679283477/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppp.Stage1.terminalBox 0 8 9 false
              [(-1,[10, 13]), (1,[0, 10]), (1,[11, 12]), (-1,[0, 12])] ((-2691679283477/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (2040306551037/5500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppp.Stage1.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-2040306551037/5500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (5855982397/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppp.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-5855982397/15625000000))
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
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (-1,[36, 58]), (1,[38, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [[(-1,[245, 269]), (1,[246, 259]), (-1,[249, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨4,0,2,1,7⟩
def clause : Clause := [[(-1,[24, 147]), (1,[14, 247]), (-1,[47, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,0,3,1,8⟩
def clause : Clause := [[(-1,[34, 148]), (-1,[14, 348]), (1,[48, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,0,3,6,7⟩
def clause : Clause := [[(-1,[35, 567]), (-1,[56, 357]), (1,[57, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,2,3,1,7⟩
def clause : Clause := [[(1,[235, 157]), (-1,[125, 357]), (-1,[257, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,0,3,4,8⟩
def clause : Clause := [[(-1,[13, 148]), (-1,[14, 138]), (1,[18, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 3 2 5 6 8
def clause : Clause := [[(-1,[256, 38]), (-1,[568, 23]), (1,[268, 35]), (-1,[258, 36])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 4 2 3 5 7
def clause : Clause := [[(-1,[235, 47]), (-1,[357, 24]), (-1,[257, 34]), (1,[237, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 1 2 4 7 9
def clause : Clause := [[(-1,[247, 19]), (-1,[479, 12]), (-1,[279, 14]), (1,[249, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 6 3 4 1 8
def clause : Clause := [[(-1,[134, 68]), (-1,[148, 36]), (1,[138, 46]), (-1,[348, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 7 2 4 1 8
def clause : Clause := [[(1,[124, 78]), (-1,[148, 27]), (-1,[128, 47]), (-1,[248, 17])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 8 2 3 6 7
def clause : Clause := [[(-1,[236, 78]), (1,[367, 28]), (-1,[267, 38]), (-1,[237, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 8 2 5 6 9
def clause : Clause := [[(-1,[256, 89]), (1,[569, 28]), (-1,[269, 58]), (-1,[259, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 8 2 1 6 7
def clause : Clause := [[(-1,[126, 78]), (1,[167, 28]), (-1,[267, 18]), (-1,[127, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 0 8 2 6 7 9
def clause : Clause := [[(-1,[267, 89]), (1,[679, 28]), (-1,[279, 68]), (-1,[269, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 4 3 1 6 9
def clause : Clause := [[(-1,[136, 249]), (-1,[169, 234]), (1,[369, 124]), (-1,[139, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.six 4 7 0 3 5 8
def clause : Clause := [[(-1,[35, 478]), (-1,[358, 47]), (1,[58, 347]), (-1,[38, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 1 7 0 3 5 8
def clause : Clause := [[(-1,[35, 178]), (-1,[358, 17]), (1,[58, 137]), (-1,[38, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 6 8 0 3 5 1
def clause : Clause := [[(1,[35, 168]), (-1,[135, 68]), (-1,[15, 368]), (-1,[13, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (1,[279]), (-1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(1,[356]), (-1,[367]), (-1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.supportPent (0,7,4,8,2) false
def clause : Clause := [(rel.index facts true).getD []]
end C43

namespace C44
def rel : Relation := Relation.supportPent (5,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C44

namespace C45
def rel : Relation := Relation.supportPent (3,8,4,7,0) true
def clause : Clause := [(rel.index facts true).getD []]
end C45

namespace C46
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C46

namespace C47
def terms : SignedPoly := earSupportTerms (0,5,4,8,3) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C47

namespace C48
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,5,0)]), (-1,[(5,6,7)]), (-1,[(0,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C48

namespace C49
def terms : SignedPoly := [((-10137/20000),[]), (1,[(1,2,4)]), (1,[(2,6,7)]), (1,[(4,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C49

namespace C50
def terms : SignedPoly := [((-10137/20000),[]), (1,[(9,2,4)]), (1,[(2,6,7)]), (1,[(4,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C50

namespace C51
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [[(1,[27]), (-1,[26]), (-1,[267]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (2,5,8) 7
def clause : Clause := [[(1,[258]), (-1,[257]), (-1,[578]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [[(1,[259]), (-1,[256]), (-1,[569]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (3,5,6) 7
def clause : Clause := [[(1,[356]), (-1,[357]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (5,6,8) 7
def clause : Clause := [[(1,[568]), (-1,[567]), (-1,[678]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨3,0,5,1,8⟩
def clause : Clause := [[(1,[35, 138]), (-1,[13, 358]), (-1,[38, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨4,2,1,6,7⟩
def clause : Clause := [[(-1,[124, 467]), (-1,[246, 147]), (1,[247, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 0 6 2 4 1 8
def clause : Clause := [[(-1,[124, 68]), (-1,[148, 26]), (1,[128, 46]), (-1,[248, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 0 7 3 4 1 8
def clause : Clause := [[(1,[134, 78]), (-1,[148, 37]), (-1,[138, 47]), (-1,[348, 17])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.supportPent (2,0,1,9,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C73

namespace C74
def terms : SignedPoly := earSupportTerms (9,2,3,8,4) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C74

namespace C75
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨0,3,4,1,8⟩
def clause : Clause := [[(1,[34, 18]), (-1,[13, 48]), (-1,[38, 14])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨4,2,1,7,9⟩
def clause : Clause := [[(1,[124, 479]), (-1,[247, 149]), (-1,[249, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨7,0,2,3,5⟩
def clause : Clause := [[(-1,[27, 357]), (-1,[37, 257]), (1,[57, 237])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 0 8 2 4 1 9
def clause : Clause := [[(1,[124, 89]), (-1,[149, 28]), (-1,[129, 48]), (-1,[249, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 4 1 0 2 8 9
def clause : Clause := [[(-1,[28, 149]), (-1,[289, 14]), (1,[89, 124]), (-1,[29, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 1 6 0 3 4 8
def clause : Clause := [[(1,[34, 168]), (-1,[348, 16]), (-1,[48, 136]), (-1,[38, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(-1,[235]), (-1,[256]), (1,[236]), (1,[356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [[(1,[456]), (-1,[457]), (-1,[567]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 2 9 4 5 1 6
def clause : Clause := [[(-1,[145, 269]), (1,[156, 249]), (-1,[146, 259]), (-1,[456, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(1,[25]), (-1,[56]), (-1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.supportPent (2,0,1,9,5) false
def clause : Clause := [(rel.index facts true).getD []]
end C89

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,7,4,8,2) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,8,4,7,0) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 0 5 4 8 3 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C48.terms (by
      have hS := p.triangle_spread (i := 2) (j := 5) (k := 0) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 5) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 5) (c := 0) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 5)|+|sarea (W 6) (W 7) (W 0)| ≤ sarea (W 3) (W 5) (W 0) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 5) := Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 0) := Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C48.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 5) (W 6) (W 7),sarea_cycle (W 0) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C49.terms (by
      have hS := p.triangle_spread (i := 7) (j := 1) (k := 4) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 1) (b := 2) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 2) (c := 4) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 2)|+|sarea (W 6) (W 7) (W 4)| ≤ sarea (W 1) (W 2) (W 4) at hS
      have hb : sarea (W 6) (W 7) (W 2) < 0 := Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C49.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 2) (W 6) (W 7),sarea_cycle (W 4) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C50.terms (by
      have hS := p.triangle_spread (i := 6) (j := 1) (k := 4) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 9) (b := 2) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 2) (c := 4) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 2)|+|sarea (W 6) (W 7) (W 4)| ≤ sarea (W 9) (W 2) (W 4) at hS
      have hb : sarea (W 6) (W 7) (W 2) < 0 := Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C50.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 2) (W 6) (W 7),sarea_cycle (W 4) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,0,1,9,7) false (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 9 2 3 8 4 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (9,2,3) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,2,3) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (2,3,8) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,8,4) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,8,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,0,1,9,5) false (by decide +kernel) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [60, 56, 34], ⟨125, true, (7451/20000)⟩⟩, ⟨.polynomial 1, [80, 70, 78, 74, 22], ⟨56, true, (36429/200000)⟩⟩, ⟨.polynomial 2, [65, 54, 63, 62, 11], ⟨246, true, (64787/500000)⟩⟩, ⟨.polynomial 3, [82, 51, 79, 53, 27], ⟨358, true, (15119/100000)⟩⟩, ⟨.polynomial 4, [70, 52, 68, 53, 7], ⟨234, true, (2751/25000)⟩⟩, ⟨.polynomial 5, [90, 44, 79, 67, 23], ⟨247, true, (123329/1000000)⟩⟩, ⟨.polynomial 6, [86, 44, 81, 54, 12], ⟨48, true, (31017/200000)⟩⟩, ⟨.polynomial 7, [2, 45, 69, 55, 13], ⟨248, true, (14147/125000)⟩⟩]
def state0 : List Endpoint := [⟨248, true, (14147/125000)⟩, ⟨48, true, (31017/200000)⟩, ⟨247, true, (123329/1000000)⟩, ⟨234, true, (2751/25000)⟩, ⟨358, true, (15119/100000)⟩, ⟨246, true, (64787/500000)⟩, ⟨56, true, (36429/200000)⟩, ⟨125, true, (7451/20000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [87, 40, 6, 54, 12], ⟨57, true, (16821/125000)⟩⟩, ⟨.polynomial 9, [8, 55, 68, 56, 24], ⟨157, true, (60869/500000)⟩⟩, ⟨.polynomial 10, [93, 47, 81, 72, 28], ⟨129, true, (99753/1000000)⟩⟩, ⟨.polynomial 11, [89, 49, 86, 55, 17], ⟨18, true, (7189/40000)⟩⟩, ⟨.polynomial 12, [90, 45, 83, 59, 14], ⟨15, true, (6307/50000)⟩⟩, ⟨.polynomial 12, [91, 46, 84, 60, 30], ⟨139, true, (126061/1000000)⟩⟩, ⟨.polynomial 13, [75, 47, 3, 54, 23], ⟨149, true, (13213/125000)⟩⟩, ⟨.polynomial 14, [75, 91, 46, 101, 73, 92, 38], ⟨268, true, (4717/50000)⟩⟩]
def state1 : List Endpoint := [⟨268, true, (4717/50000)⟩, ⟨149, true, (13213/125000)⟩, ⟨139, true, (126061/1000000)⟩, ⟨15, true, (6307/50000)⟩, ⟨18, true, (7189/40000)⟩, ⟨129, true, (99753/1000000)⟩, ⟨157, true, (60869/500000)⟩, ⟨57, true, (16821/125000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [83, 90, 62, 101, 75, 96, 35], ⟨237, true, (66223/500000)⟩⟩, ⟨.polynomial 16, [11, 88, 52, 100, 68, 92, 27], ⟨17, true, (56089/500000)⟩⟩, ⟨.polynomial 17, [67, 87, 56, 95, 66, 90, 21], ⟨46, true, (4903/40000)⟩⟩, ⟨.polynomial 18, [57, 100, 73, 93, 11, 1, 30], ⟨78, true, (142993/1000000)⟩⟩, ⟨.polynomial 19, [85, 0, 73, 96, 3, 89, 45], ⟨367, true, (53247/500000)⟩⟩, ⟨.polynomial 20, [81, 89, 73, 94, 78, 90, 46], ⟨569, true, (85921/500000)⟩⟩, ⟨.polynomial 21, [78, 2, 75, 10, 77, 91, 47], ⟨167, true, (4623/40000)⟩⟩, ⟨.polynomial 22, [76, 91, 74, 92, 75, 3, 48], ⟨679, true, (64027/500000)⟩⟩]
def state2 : List Endpoint := [⟨679, true, (64027/500000)⟩, ⟨167, true, (4623/40000)⟩, ⟨569, true, (85921/500000)⟩, ⟨367, true, (53247/500000)⟩, ⟨78, true, (142993/1000000)⟩, ⟨46, true, (4903/40000)⟩, ⟨17, true, (56089/500000)⟩, ⟨237, true, (66223/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [69, 85, 53, 19, 10, 21, 35], ⟨369, true, (105749/1000000)⟩⟩, ⟨.polynomial 24, [102, 83, 94, 92, 101, 85, 52], ⟨368, true, (124219/1000000)⟩⟩, ⟨.polynomial 25, [101, 85, 65, 110, 100, 25, 38], ⟨17, true, (16441/125000)⟩⟩, ⟨.polynomial 26, [106, 63, 23, 101, 103, 69, 43], ⟨347, true, (133939/1000000)⟩⟩, ⟨.polynomial 27, [107, 56, 24, 1, 104, 18, 44], ⟨137, true, (151673/1000000)⟩⟩, ⟨.polynomial 28, [76, 98, 16, 3, 107, 60, 52], ⟨168, true, (174377/1000000)⟩⟩, ⟨.polynomial 29, [112, 11, 27], ⟨24, true, (345149/1000000)⟩⟩, ⟨.polynomial 30, [113, 100, 15], ⟨28, true, (14017/50000)⟩⟩]
def state3 : List Endpoint := [⟨28, true, (14017/50000)⟩, ⟨24, true, (345149/1000000)⟩, ⟨168, true, (174377/1000000)⟩, ⟨137, true, (151673/1000000)⟩, ⟨347, true, (133939/1000000)⟩, ⟨17, true, (16441/125000)⟩, ⟨368, true, (124219/1000000)⟩, ⟨369, true, (105749/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [55, 23, 78], ⟨37, false, (298769/500000)⟩⟩, ⟨.polynomial 32, [110, 103, 12], ⟨37, true, (146247/500000)⟩⟩, ⟨.polynomial 33, [111, 103, 8], ⟨38, true, (310219/1000000)⟩⟩, ⟨.polynomial 34, [109, 8, 74], ⟨14, true, (39691/125000)⟩⟩, ⟨.polynomial 35, [19, 95, 82], ⟨235, true, (159223/500000)⟩⟩, ⟨.polynomial 36, [31, 96, 79], ⟨245, true, (309329/1000000)⟩⟩, ⟨.polynomial 37, [98, 90, 16], ⟨259, true, (178921/500000)⟩⟩, ⟨.polynomial 38, [95, 92, 16], ⟨127, true, (12063/40000)⟩⟩]
def state4 : List Endpoint := [⟨127, true, (12063/40000)⟩, ⟨259, true, (178921/500000)⟩, ⟨245, true, (309329/1000000)⟩, ⟨235, true, (159223/500000)⟩, ⟨14, true, (39691/125000)⟩, ⟨38, true, (310219/1000000)⟩, ⟨37, true, (146247/500000)⟩, ⟨37, false, (298769/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨127, true, (12063/40000)⟩, ⟨259, true, (178921/500000)⟩, ⟨245, true, (309329/1000000)⟩, ⟨235, true, (159223/500000)⟩, ⟨14, true, (39691/125000)⟩, ⟨38, true, (310219/1000000)⟩, ⟨37, true, (146247/500000)⟩, ⟨37, false, (298769/500000)⟩, ⟨28, true, (14017/50000)⟩, ⟨24, true, (345149/1000000)⟩, ⟨168, true, (174377/1000000)⟩, ⟨137, true, (151673/1000000)⟩, ⟨347, true, (133939/1000000)⟩, ⟨17, true, (16441/125000)⟩, ⟨369, true, (105749/1000000)⟩, ⟨679, true, (64027/500000)⟩, ⟨367, true, (53247/500000)⟩, ⟨46, true, (4903/40000)⟩, ⟨268, true, (4717/50000)⟩, ⟨149, true, (13213/125000)⟩, ⟨15, true, (6307/50000)⟩, ⟨157, true, (60869/500000)⟩, ⟨57, true, (16821/125000)⟩, ⟨248, true, (14147/125000)⟩, ⟨48, true, (31017/200000)⟩, ⟨358, true, (15119/100000)⟩, ⟨246, true, (64787/500000)⟩, ⟨56, true, (36429/200000)⟩, ⟨158, false, (164372971247/250000000000)⟩, ⟨489, false, (97427609931/200000000000)⟩, ⟨135, false, (412553/500000)⟩, ⟨134, false, (13149103953/15625000000)⟩, ⟨128, false, (9129332585201/11000000000000)⟩, ⟨127, false, (31098511387/50000000000)⟩, ⟨259, false, (139671/200000)⟩, ⟨249, false, (873249/1000000)⟩, ⟨124, false, (861566765497/1000000000000)⟩, ⟨245, false, (328983325929/500000000000)⟩, ⟨239, false, (139671/200000)⟩, ⟨236, false, (54971293167/200000000000)⟩, ⟨235, false, (139671/200000)⟩, ⟨58, false, (390288282333/500000000000)⟩, ⟨14, false, (366859/500000)⟩, ⟨45, false, (2558492253/3906250000)⟩, ⟨39, false, (773207771341/1000000000000)⟩, ⟨38, false, (2990626471309/5500000000000)⟩, ⟨13, false, (151348781027/250000000000)⟩, ⟨35, false, (412553/500000)⟩, ⟨34, false, (374817083537/500000000000)⟩, ⟨28, false, (5326035051149/11000000000000)⟩, ⟨27, false, (234651711633/500000000000)⟩, ⟨25, false, (626640125521/1000000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨568, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (155339775757/1000000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (541610239047/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (67179100833/125000000000)⟩, ⟨345, true, (87447/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨89, true, (2691679283477/11000000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 19, 21, 24, 25, 27, 30, 31, 32, 33, 36, 37, 38, 40, 41, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 70, 71, 72, 73, 75, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 92, 93, 96, 99, 100, 101, 102, 104, 105, 106, 108, 109, 110, 111, 112, 114, 117, 118, 119, 121, 122, 123, 126] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [72, 18, 10], ⟨128, true, (361717/1000000)⟩⟩, ⟨.polynomial 40, [72, 71, 16], ⟨279, true, (157027/500000)⟩⟩, ⟨.polynomial 41, [67, 18, 57], ⟨356, true, (146247/500000)⟩⟩, ⟨.polynomial 42, [24, 56, 55], ⟨158, true, (153869/500000)⟩⟩, ⟨.polynomial 43, [93, 53], ⟨78, true, (146949/1000000)⟩⟩, ⟨.polynomial 44, [6, 56], ⟨59, true, (27729/200000)⟩⟩, ⟨.polynomial 45, [11, 13], ⟨378, true, (64509/500000)⟩⟩, ⟨.polynomial 46, [10, 44], ⟨234, true, (113629/1000000)⟩⟩]
def state5 : List Endpoint := [⟨234, true, (113629/1000000)⟩, ⟨378, true, (64509/500000)⟩, ⟨59, true, (27729/200000)⟩, ⟨78, true, (146949/1000000)⟩, ⟨158, true, (153869/500000)⟩, ⟨356, true, (146247/500000)⟩, ⟨279, true, (157027/500000)⟩, ⟨128, true, (361717/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [58, 79, 90, 98, 13, 85, 1], ⟨368, true, (71591/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [58, 27, 90, 99, 13, 85, 67], ⟨146, true, (183109/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [59, 28, 91, 100, 23, 10, 62], ⟨167, true, (140569/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [58, 76, 33, 17, 35, 78, 72], ⟨478, true, (99997/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [58, 76, 96, 98, 36, 79, 70], ⟨468, true, (13111/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [58, 4, 94, 99, 60, 38], ⟨356, false, (103401/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [59, 5, 95, 100, 99, 26, 2], ⟨467, true, (50599/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [60, 6, 96, 101, 35, 81, 11], ⟨156, true, (228259/1000000)⟩⟩]
def state6 : List Endpoint := [⟨156, true, (228259/1000000)⟩, ⟨467, true, (50599/500000)⟩, ⟨356, false, (103401/200000)⟩, ⟨468, true, (13111/100000)⟩, ⟨478, true, (99997/1000000)⟩, ⟨167, true, (140569/1000000)⟩, ⟨146, true, (183109/500000)⟩, ⟨368, true, (71591/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [59, 78, 38, 101, 97, 3, 70], ⟨678, true, (3181/25000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [59, 76, 30, 102, 26, 93], ⟨247, true, (131713/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,8, false⟩, [60, 77, 31, 103, 26, 41, 17], ⟨278, true, (165867/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [60, 72, 14, 41, 111, 22, 96], ⟨237, true, (135441/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 2,9, false⟩, [60, 85, 93, 0, 58, 54], ⟨279, false, (121071/200000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [59, 35, 91, 99, 112, 108, 104], ⟨16, true, (117769/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [58, 12, 94, 48, 23, 82, 78], ⟨569, true, (205573/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [58, 80, 21, 5, 114, 27, 106], ⟨17, true, (43437/250000)⟩⟩]
def state7 : List Endpoint := [⟨17, true, (43437/250000)⟩, ⟨569, true, (205573/1000000)⟩, ⟨16, true, (117769/1000000)⟩, ⟨279, false, (121071/200000)⟩, ⟨237, true, (135441/1000000)⟩, ⟨278, true, (165867/1000000)⟩, ⟨247, true, (131713/1000000)⟩, ⟨678, true, (3181/25000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨17, true, (43437/250000)⟩, ⟨569, true, (205573/1000000)⟩, ⟨16, true, (117769/1000000)⟩, ⟨279, false, (121071/200000)⟩, ⟨278, true, (165867/1000000)⟩, ⟨678, true, (3181/25000)⟩, ⟨156, true, (228259/1000000)⟩, ⟨467, true, (50599/500000)⟩, ⟨356, false, (103401/200000)⟩, ⟨167, true, (140569/1000000)⟩, ⟨368, true, (71591/500000)⟩, ⟨234, true, (113629/1000000)⟩, ⟨59, true, (27729/200000)⟩, ⟨356, true, (146247/500000)⟩, ⟨279, true, (157027/500000)⟩, ⟨245, true, (309329/1000000)⟩, ⟨235, true, (159223/500000)⟩, ⟨38, true, (310219/1000000)⟩, ⟨137, true, (151673/1000000)⟩, ⟨347, true, (133939/1000000)⟩, ⟨367, true, (53247/500000)⟩, ⟨46, true, (4903/40000)⟩, ⟨149, true, (13213/125000)⟩, ⟨157, true, (60869/500000)⟩, ⟨248, true, (14147/125000)⟩, ⟨56, true, (36429/200000)⟩, ⟨158, false, (164372971247/250000000000)⟩, ⟨489, false, (97427609931/200000000000)⟩, ⟨135, false, (412553/500000)⟩, ⟨134, false, (13149103953/15625000000)⟩, ⟨128, false, (9129332585201/11000000000000)⟩, ⟨127, false, (31098511387/50000000000)⟩, ⟨259, false, (139671/200000)⟩, ⟨249, false, (873249/1000000)⟩, ⟨124, false, (861566765497/1000000000000)⟩, ⟨245, false, (328983325929/500000000000)⟩, ⟨239, false, (139671/200000)⟩, ⟨236, false, (54971293167/200000000000)⟩, ⟨58, false, (390288282333/500000000000)⟩, ⟨14, false, (366859/500000)⟩, ⟨45, false, (2558492253/3906250000)⟩, ⟨39, false, (773207771341/1000000000000)⟩, ⟨38, false, (2990626471309/5500000000000)⟩, ⟨13, false, (151348781027/250000000000)⟩, ⟨35, false, (412553/500000)⟩, ⟨34, false, (374817083537/500000000000)⟩, ⟨28, false, (5326035051149/11000000000000)⟩, ⟨27, false, (234651711633/500000000000)⟩, ⟨25, false, (626640125521/1000000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (155339775757/1000000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (541610239047/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (67179100833/125000000000)⟩, ⟨345, true, (87447/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨89, true, (2691679283477/11000000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 5, 7, 8, 9, 10, 13, 15, 16, 18, 21, 22, 26, 27, 29, 35, 36, 40, 41, 43, 45, 47, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 107, 109, 110, 111, 112, 114, 115, 116] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [32, 1, 65, 69, 15, 70], ⟨246, true, (133613/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,1, true⟩, [33, 2, 66, 70, 35, 59, 23], ⟨146, false, (298667/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [33, 11, 68, 69, 13, 65, 21], ⟨346, true, (36007/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [31, 26, 21, 63, 65, 59, 56], ⟨478, true, (28491/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [12, 55, 24, 64, 65, 10], ⟨157, true, (27697/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [3, 14, 12, 59, 76, 4], ⟨247, true, (138377/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [32, 55, 56, 1, 86, 85, 23], ⟨37, true, (13771/40000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [33, 56, 57, 2, 32, 9, 82], ⟨67, true, (13639/125000)⟩⟩]
def state8 : List Endpoint := [⟨67, true, (13639/125000)⟩, ⟨37, true, (13771/40000)⟩, ⟨247, true, (138377/1000000)⟩, ⟨157, true, (27697/200000)⟩, ⟨478, true, (28491/250000)⟩, ⟨346, true, (36007/200000)⟩, ⟨146, false, (298667/500000)⟩, ⟨246, true, (133613/1000000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [34, 57, 58, 3, 24, 81, 80], ⟨237, true, (151197/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [35, 58, 59, 4, 22, 68, 19], ⟨367, true, (131787/1000000)⟩⟩, ⟨.polynomial 47, [90, 52], ⟨58, true, (401583/1000000)⟩⟩, ⟨.polynomial 48, [3, 62], ⟨35, true, (354481/500000)⟩⟩, ⟨.polynomial 49, [78, 19], ⟨124, true, (87631/125000)⟩⟩, ⟨.polynomial 50, [79, 20], ⟨249, true, (87631/125000)⟩⟩, ⟨.polynomial 51, [95, 35, 13], ⟨24, true, (87297/250000)⟩⟩, ⟨.polynomial 52, [96, 7, 81], ⟨27, true, (36889/125000)⟩⟩]
def state9 : List Endpoint := [⟨27, true, (36889/125000)⟩, ⟨24, true, (87297/250000)⟩, ⟨249, true, (87631/125000)⟩, ⟨124, true, (87631/125000)⟩, ⟨35, true, (354481/500000)⟩, ⟨58, true, (401583/1000000)⟩, ⟨367, true, (131787/1000000)⟩, ⟨237, true, (151197/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 53, [94, 37, 13], ⟨34, true, (39561/100000)⟩⟩, ⟨.polynomial 54, [95, 19, 76], ⟨13, true, (303769/1000000)⟩⟩, ⟨.polynomial 55, [96, 93, 28], ⟨38, true, (164591/500000)⟩⟩, ⟨.polynomial 56, [96, 19, 73], ⟨14, true, (89937/250000)⟩⟩, ⟨.polynomial 57, [11, 88, 80], ⟨235, true, (337197/1000000)⟩⟩, ⟨.polynomial 58, [15, 89, 78], ⟨245, true, (324377/1000000)⟩⟩, ⟨.polynomial 59, [90, 26, 72], ⟨258, true, (351867/1000000)⟩⟩, ⟨.polynomial 60, [92, 88, 24], ⟨259, true, (391573/1000000)⟩⟩]
def state10 : List Endpoint := [⟨259, true, (391573/1000000)⟩, ⟨258, true, (351867/1000000)⟩, ⟨245, true, (324377/1000000)⟩, ⟨235, true, (337197/1000000)⟩, ⟨14, true, (89937/250000)⟩, ⟨38, true, (164591/500000)⟩, ⟨13, true, (303769/1000000)⟩, ⟨34, true, (39561/100000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 61, [91, 90, 33], ⟨127, true, (326569/1000000)⟩⟩, ⟨.polynomial 62, [85, 15, 76], ⟨356, true, (317787/1000000)⟩⟩, ⟨.polynomial 63, [80, 22, 75], ⟨148, true, (74991/250000)⟩⟩, ⟨.polynomial 64, [22, 77, 76], ⟨158, true, (64897/200000)⟩⟩, ⟨.polynomial 65, [79, 78, 33], ⟨568, true, (7831/25000)⟩⟩, ⟨.polynomial 66, [17, 105, 11, 41, 70], ⟨15, true, (139741/1000000)⟩⟩, ⟨.polynomial 1, [18, 105, 108, 19, 72], ⟨56, true, (189941/1000000)⟩⟩, ⟨.polynomial 67, [104, 55, 103, 18, 61], ⟨234, true, (116603/1000000)⟩⟩]
def state11 : List Endpoint := [⟨234, true, (116603/1000000)⟩, ⟨56, true, (189941/1000000)⟩, ⟨15, true, (139741/1000000)⟩, ⟨568, true, (7831/25000)⟩, ⟨158, true, (64897/200000)⟩, ⟨148, true, (74991/250000)⟩, ⟨356, true, (317787/1000000)⟩, ⟨127, true, (326569/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 2, [10, 97, 18, 101, 64], ⟨246, true, (27311/200000)⟩⟩, ⟨.polynomial 3, [21, 95, 14, 97, 78], ⟨358, true, (82377/500000)⟩⟩, ⟨.polynomial 68, [16, 0, 15, 95, 78], ⟨138, true, (138367/500000)⟩⟩, ⟨.polynomial 6, [18, 8, 15, 97, 64], ⟨48, true, (180769/1000000)⟩⟩, ⟨.polynomial 7, [4, 9, 23, 98, 65], ⟨248, true, (29759/250000)⟩⟩, ⟨.polynomial 69, [24, 44, 4, 91, 35], ⟨247, true, (140029/1000000)⟩⟩, ⟨.polynomial 8, [26, 89, 7, 98, 46], ⟨57, true, (5053/31250)⟩⟩, ⟨.polynomial 10, [121, 61, 115, 26, 78], ⟨129, true, (102257/1000000)⟩⟩]
def state12 : List Endpoint := [⟨129, true, (102257/1000000)⟩, ⟨57, true, (5053/31250)⟩, ⟨247, true, (140029/1000000)⟩, ⟨248, true, (29759/250000)⟩, ⟨48, true, (180769/1000000)⟩, ⟨138, true, (138367/500000)⟩, ⟨358, true, (82377/500000)⟩, ⟨246, true, (27311/200000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨129, true, (102257/1000000)⟩, ⟨57, true, (5053/31250)⟩, ⟨247, true, (140029/1000000)⟩, ⟨248, true, (29759/250000)⟩, ⟨48, true, (180769/1000000)⟩, ⟨138, true, (138367/500000)⟩, ⟨358, true, (82377/500000)⟩, ⟨246, true, (27311/200000)⟩, ⟨15, true, (139741/1000000)⟩, ⟨568, true, (7831/25000)⟩, ⟨158, true, (64897/200000)⟩, ⟨148, true, (74991/250000)⟩, ⟨356, true, (317787/1000000)⟩, ⟨127, true, (326569/1000000)⟩, ⟨259, true, (391573/1000000)⟩, ⟨258, true, (351867/1000000)⟩, ⟨235, true, (337197/1000000)⟩, ⟨14, true, (89937/250000)⟩, ⟨38, true, (164591/500000)⟩, ⟨13, true, (303769/1000000)⟩, ⟨34, true, (39561/100000)⟩, ⟨27, true, (36889/125000)⟩, ⟨24, true, (87297/250000)⟩, ⟨249, true, (87631/125000)⟩, ⟨124, true, (87631/125000)⟩, ⟨35, true, (354481/500000)⟩, ⟨367, true, (131787/1000000)⟩, ⟨67, true, (13639/125000)⟩, ⟨37, true, (13771/40000)⟩, ⟨157, true, (27697/200000)⟩, ⟨478, true, (28491/250000)⟩, ⟨17, true, (43437/250000)⟩, ⟨16, true, (117769/1000000)⟩, ⟨279, false, (121071/200000)⟩, ⟨279, true, (157027/500000)⟩, ⟨158, false, (164372971247/250000000000)⟩, ⟨489, false, (97427609931/200000000000)⟩, ⟨135, false, (412553/500000)⟩, ⟨134, false, (13149103953/15625000000)⟩, ⟨128, false, (9129332585201/11000000000000)⟩, ⟨127, false, (31098511387/50000000000)⟩, ⟨259, false, (139671/200000)⟩, ⟨249, false, (873249/1000000)⟩, ⟨124, false, (861566765497/1000000000000)⟩, ⟨245, false, (328983325929/500000000000)⟩, ⟨239, false, (139671/200000)⟩, ⟨236, false, (54971293167/200000000000)⟩, ⟨58, false, (390288282333/500000000000)⟩, ⟨14, false, (366859/500000)⟩, ⟨45, false, (2558492253/3906250000)⟩, ⟨39, false, (773207771341/1000000000000)⟩, ⟨38, false, (2990626471309/5500000000000)⟩, ⟨13, false, (151348781027/250000000000)⟩, ⟨35, false, (412553/500000)⟩, ⟨34, false, (374817083537/500000000000)⟩, ⟨28, false, (5326035051149/11000000000000)⟩, ⟨27, false, (234651711633/500000000000)⟩, ⟨25, false, (626640125521/1000000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (155339775757/1000000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (541610239047/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (67179100833/125000000000)⟩, ⟨345, true, (87447/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨89, true, (2691679283477/11000000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 32, 33, 35, 36, 40, 42, 43, 54, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 112, 113, 114, 115, 116, 117, 118, 121, 122, 123] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 13, [23, 61, 0, 63, 41], ⟨149, true, (3343/31250)⟩⟩, ⟨.polynomial 14, [78, 19, 10, 88, 16, 85, 54], ⟨268, true, (112069/1000000)⟩⟩, ⟨.polynomial 15, [18, 85, 70, 24, 78, 22, 51], ⟨237, true, (4801/31250)⟩⟩, ⟨.polynomial 70, [27, 84, 14, 88, 6, 35, 42], ⟨46, true, (129061/1000000)⟩⟩, ⟨.polynomial 71, [15, 32, 9, 87, 74, 35, 42], ⟨78, true, (86249/500000)⟩⟩, ⟨.polynomial 22, [79, 85, 39, 86, 78, 0, 60], ⟨679, true, (28091/200000)⟩⟩, ⟨.polynomial 24, [90, 21, 87, 22, 24, 83, 63], ⟨368, true, (75559/500000)⟩⟩, ⟨.polynomial 26, [32, 37, 13, 90, 25, 72, 54], ⟨347, true, (162357/1000000)⟩⟩]
def state13 : List Endpoint := [⟨347, true, (162357/1000000)⟩, ⟨368, true, (75559/500000)⟩, ⟨679, true, (28091/200000)⟩, ⟨78, true, (86249/500000)⟩, ⟨46, true, (129061/1000000)⟩, ⟨237, true, (4801/31250)⟩, ⟨268, true, (112069/1000000)⟩, ⟨149, true, (3343/31250)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 27, [33, 66, 14, 39, 26, 37, 55], ⟨137, true, (179541/1000000)⟩⟩, ⟨.polynomial 28, [78, 90, 17, 2, 28, 18, 62], ⟨168, true, (201961/1000000)⟩⟩, ⟨.polynomial 30, [95, 91, 8], ⟨28, true, (298069/1000000)⟩⟩, ⟨.polynomial 31, [64, 12, 79], ⟨37, false, (57041/100000)⟩⟩, ⟨.polynomial 33, [96, 93, 5], ⟨38, true, (168559/500000)⟩⟩, ⟨.polynomial 72, [14, 8, 72], ⟨58, true, (213597/500000)⟩⟩, ⟨.polynomial 35, [11, 90, 82], ⟨235, true, (21227/62500)⟩⟩, ⟨.polynomial 36, [17, 91, 80], ⟨245, true, (326029/1000000)⟩⟩]
def state14 : List Endpoint := [⟨245, true, (326029/1000000)⟩, ⟨235, true, (21227/62500)⟩, ⟨58, true, (213597/500000)⟩, ⟨38, true, (168559/500000)⟩, ⟨37, false, (57041/100000)⟩, ⟨28, true, (298069/1000000)⟩, ⟨168, true, (201961/1000000)⟩, ⟨137, true, (179541/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 39, [91, 14, 6], ⟨128, true, (40703/100000)⟩⟩, ⟨.polynomial 40, [91, 90, 11], ⟨279, true, (65291/200000)⟩⟩, ⟨.polynomial 44, [32, 75], ⟨59, true, (75857/500000)⟩⟩, ⟨.polynomial 73, [40, 52], ⟨29, true, (753/6250)⟩⟩, ⟨.polynomial 45, [7, 8], ⟨378, true, (29829/200000)⟩⟩, ⟨.polynomial 46, [6, 65], ⟨234, true, (121189/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [78, 96, 49, 107, 9, 100, 1], ⟨368, true, (152501/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [78, 21, 104, 108, 40, 47, 34], ⟨146, true, (390839/1000000)⟩⟩]
def state15 : List Endpoint := [⟨146, true, (390839/1000000)⟩, ⟨368, true, (152501/1000000)⟩, ⟨234, true, (121189/1000000)⟩, ⟨378, true, (29829/200000)⟩, ⟨29, true, (753/6250)⟩, ⟨59, true, (75857/500000)⟩, ⟨279, true, (65291/200000)⟩, ⟨128, true, (40703/100000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [79, 22, 105, 109, 55, 37, 82], ⟨167, true, (19569/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [77, 92, 57, 109, 29, 95, 36], ⟨468, true, (34569/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [77, 3, 107, 110, 51, 12], ⟨56, true, (194321/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [78, 4, 108, 111, 80, 33], ⟨356, false, (102937/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [79, 5, 109, 112, 111, 20, 58], ⟨467, true, (108447/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [80, 6, 110, 113, 37, 98, 39], ⟨156, true, (30009/125000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [79, 95, 31, 113, 111, 4, 39], ⟨678, true, (135449/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,8, false⟩, [79, 93, 62, 114, 20, 34, 14], ⟨278, true, (22279/125000)⟩⟩]
def state16 : List Endpoint := [⟨278, true, (22279/125000)⟩, ⟨678, true, (135449/1000000)⟩, ⟨156, true, (30009/125000)⟩, ⟨467, true, (108447/1000000)⟩, ⟨356, false, (102937/200000)⟩, ⟨56, true, (194321/1000000)⟩, ⟨468, true, (34569/250000)⟩, ⟨167, true, (19569/125000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 4,9, false⟩, [75, 8, 107, 39, 55, 31], ⟨469, true, (5234/15625)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [76, 9, 108, 40, 47, 96, 94], ⟨569, true, (228443/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [77, 96, 47, 36, 57, 33], ⟨479, true, (93059/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [77, 2, 108, 42, 121, 52, 117], ⟨16, true, (1897/15625)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [78, 1, 18, 38, 122, 53, 118], ⟨17, true, (2409/12500)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [78, 3, 110, 114, 21, 60], ⟨246, true, (5471/40000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,1, true⟩, [79, 4, 111, 115, 81, 104, 37], ⟨146, false, (119433/200000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [79, 14, 113, 114, 17, 110, 31], ⟨346, true, (189583/1000000)⟩⟩]
def state17 : List Endpoint := [⟨346, true, (189583/1000000)⟩, ⟨146, false, (119433/200000)⟩, ⟨246, true, (5471/40000)⟩, ⟨17, true, (2409/12500)⟩, ⟨16, true, (1897/15625)⟩, ⟨479, true, (93059/1000000)⟩, ⟨569, true, (228443/1000000)⟩, ⟨469, true, (5234/15625)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨346, true, (189583/1000000)⟩, ⟨146, false, (119433/200000)⟩, ⟨246, true, (5471/40000)⟩, ⟨17, true, (2409/12500)⟩, ⟨16, true, (1897/15625)⟩, ⟨569, true, (228443/1000000)⟩, ⟨278, true, (22279/125000)⟩, ⟨678, true, (135449/1000000)⟩, ⟨156, true, (30009/125000)⟩, ⟨467, true, (108447/1000000)⟩, ⟨356, false, (102937/200000)⟩, ⟨56, true, (194321/1000000)⟩, ⟨167, true, (19569/125000)⟩, ⟨146, true, (390839/1000000)⟩, ⟨368, true, (152501/1000000)⟩, ⟨234, true, (121189/1000000)⟩, ⟨29, true, (753/6250)⟩, ⟨59, true, (75857/500000)⟩, ⟨279, true, (65291/200000)⟩, ⟨235, true, (21227/62500)⟩, ⟨38, true, (168559/500000)⟩, ⟨28, true, (298069/1000000)⟩, ⟨137, true, (179541/1000000)⟩, ⟨78, true, (86249/500000)⟩, ⟨46, true, (129061/1000000)⟩, ⟨149, true, (3343/31250)⟩, ⟨248, true, (29759/250000)⟩, ⟨48, true, (180769/1000000)⟩, ⟨148, true, (74991/250000)⟩, ⟨356, true, (317787/1000000)⟩, ⟨13, true, (303769/1000000)⟩, ⟨249, true, (87631/125000)⟩, ⟨124, true, (87631/125000)⟩, ⟨35, true, (354481/500000)⟩, ⟨367, true, (131787/1000000)⟩, ⟨157, true, (27697/200000)⟩, ⟨478, true, (28491/250000)⟩, ⟨279, false, (121071/200000)⟩, ⟨158, false, (164372971247/250000000000)⟩, ⟨489, false, (97427609931/200000000000)⟩, ⟨135, false, (412553/500000)⟩, ⟨134, false, (13149103953/15625000000)⟩, ⟨128, false, (9129332585201/11000000000000)⟩, ⟨127, false, (31098511387/50000000000)⟩, ⟨259, false, (139671/200000)⟩, ⟨249, false, (873249/1000000)⟩, ⟨124, false, (861566765497/1000000000000)⟩, ⟨245, false, (328983325929/500000000000)⟩, ⟨239, false, (139671/200000)⟩, ⟨236, false, (54971293167/200000000000)⟩, ⟨58, false, (390288282333/500000000000)⟩, ⟨14, false, (366859/500000)⟩, ⟨45, false, (2558492253/3906250000)⟩, ⟨39, false, (773207771341/1000000000000)⟩, ⟨38, false, (2990626471309/5500000000000)⟩, ⟨35, false, (412553/500000)⟩, ⟨34, false, (374817083537/500000000000)⟩, ⟨28, false, (5326035051149/11000000000000)⟩, ⟨25, false, (626640125521/1000000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (155339775757/1000000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (541610239047/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (67179100833/125000000000)⟩, ⟨345, true, (87447/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 6, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 20, 21, 22, 25, 27, 29, 31, 35, 36, 39, 43, 44, 51, 52, 59, 63, 64, 65, 66, 69, 70, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 121, 122, 123, 124, 125, 126, 127] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 4,8, true⟩, [43, 12, 75, 76, 26, 28, 36], ⟨468, true, (35763/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [41, 36, 23, 70, 72, 66, 29], ⟨478, true, (116327/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [12, 63, 36, 71, 35, 13], ⟨57, true, (10201/62500)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [13, 64, 37, 72, 73, 11], ⟨157, true, (35311/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [5, 16, 13, 67, 36, 6], ⟨247, true, (148613/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [43, 64, 65, 1, 38, 35, 25], ⟨37, true, (184123/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [44, 65, 66, 2, 17, 10, 87], ⟨67, true, (111349/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [45, 66, 67, 3, 26, 87, 86], ⟨237, true, (77097/500000)⟩⟩]
def state18 : List Endpoint := [⟨237, true, (77097/500000)⟩, ⟨67, true, (111349/1000000)⟩, ⟨37, true, (184123/500000)⟩, ⟨247, true, (148613/1000000)⟩, ⟨157, true, (35311/250000)⟩, ⟨57, true, (10201/62500)⟩, ⟨478, true, (116327/1000000)⟩, ⟨468, true, (35763/250000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [46, 67, 68, 4, 37, 76, 22], ⟨367, true, (137577/1000000)⟩⟩, ⟨.polynomial 74, [40, 48], ⟨289, true, (87283/200000)⟩⟩, ⟨.polynomial 48, [3, 71], ⟨35, true, (711199/1000000)⟩⟩, ⟨.polynomial 49, [86, 20], ⟨124, true, (708297/1000000)⟩⟩, ⟨.polynomial 50, [87, 21], ⟨249, true, (708297/1000000)⟩⟩, ⟨.polynomial 52, [98, 6, 88], ⟨27, true, (297349/1000000)⟩⟩, ⟨.polynomial 53, [98, 38, 14], ⟨34, true, (102911/250000)⟩⟩, ⟨.polynomial 75, [70, 9, 84], ⟨57, false, (18193/50000)⟩⟩]
def state19 : List Endpoint := [⟨57, false, (18193/50000)⟩, ⟨34, true, (102911/250000)⟩, ⟨27, true, (297349/1000000)⟩, ⟨249, true, (708297/1000000)⟩, ⟨124, true, (708297/1000000)⟩, ⟨35, true, (711199/1000000)⟩, ⟨289, true, (87283/200000)⟩, ⟨367, true, (137577/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 54, [100, 20, 84], ⟨13, true, (19213/62500)⟩⟩, ⟨.polynomial 55, [101, 98, 31], ⟨38, true, (338501/1000000)⟩⟩, ⟨.polynomial 56, [101, 21, 81], ⟨14, true, (2367/6250)⟩⟩, ⟨.polynomial 76, [16, 42, 79], ⟨58, true, (214357/500000)⟩⟩, ⟨.polynomial 57, [12, 97, 89], ⟨235, true, (170097/500000)⟩⟩, ⟨.polynomial 58, [16, 98, 87], ⟨245, true, (334613/1000000)⟩⟩, ⟨.polynomial 59, [99, 28, 82], ⟨258, true, (45529/125000)⟩⟩, ⟨.polynomial 60, [101, 97, 28], ⟨259, true, (414443/1000000)⟩⟩]
def state20 : List Endpoint := [⟨259, true, (414443/1000000)⟩, ⟨258, true, (45529/125000)⟩, ⟨245, true, (334613/1000000)⟩, ⟨235, true, (170097/500000)⟩, ⟨58, true, (214357/500000)⟩, ⟨14, true, (2367/6250)⟩, ⟨38, true, (338501/1000000)⟩, ⟨13, true, (19213/62500)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 61, [100, 99, 36], ⟨127, true, (42819/125000)⟩⟩, ⟨.polynomial 62, [94, 16, 86], ⟨356, true, (323577/1000000)⟩⟩, ⟨.polynomial 63, [89, 24, 85], ⟨148, true, (302327/1000000)⟩⟩, ⟨.polynomial 64, [23, 87, 86], ⟨158, true, (81811/250000)⟩⟩, ⟨.polynomial 65, [89, 88, 35], ⟨568, true, (321449/1000000)⟩⟩, ⟨.polynomial 77, [12, 56, 11, 10, 85], ⟨18, true, (122571/500000)⟩⟩, ⟨.polynomial 66, [19, 112, 13, 47, 83], ⟨15, true, (145859/1000000)⟩⟩, ⟨.polynomial 1, [20, 112, 115, 11, 85], ⟨56, true, (48741/250000)⟩⟩]
def state21 : List Endpoint := [⟨56, true, (48741/250000)⟩, ⟨15, true, (145859/1000000)⟩, ⟨18, true, (122571/500000)⟩, ⟨568, true, (321449/1000000)⟩, ⟨158, true, (81811/250000)⟩, ⟨148, true, (302327/1000000)⟩, ⟨356, true, (323577/1000000)⟩, ⟨127, true, (42819/125000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨56, true, (48741/250000)⟩, ⟨15, true, (145859/1000000)⟩, ⟨18, true, (122571/500000)⟩, ⟨568, true, (321449/1000000)⟩, ⟨158, true, (81811/250000)⟩, ⟨148, true, (302327/1000000)⟩, ⟨356, true, (323577/1000000)⟩, ⟨127, true, (42819/125000)⟩, ⟨259, true, (414443/1000000)⟩, ⟨258, true, (45529/125000)⟩, ⟨245, true, (334613/1000000)⟩, ⟨235, true, (170097/500000)⟩, ⟨14, true, (2367/6250)⟩, ⟨38, true, (338501/1000000)⟩, ⟨13, true, (19213/62500)⟩, ⟨57, false, (18193/50000)⟩, ⟨34, true, (102911/250000)⟩, ⟨27, true, (297349/1000000)⟩, ⟨249, true, (708297/1000000)⟩, ⟨124, true, (708297/1000000)⟩, ⟨35, true, (711199/1000000)⟩, ⟨289, true, (87283/200000)⟩, ⟨367, true, (137577/1000000)⟩, ⟨37, true, (184123/500000)⟩, ⟨157, true, (35311/250000)⟩, ⟨478, true, (116327/1000000)⟩, ⟨468, true, (35763/250000)⟩, ⟨146, false, (119433/200000)⟩, ⟨17, true, (2409/12500)⟩, ⟨16, true, (1897/15625)⟩, ⟨467, true, (108447/1000000)⟩, ⟨356, false, (102937/200000)⟩, ⟨146, true, (390839/1000000)⟩, ⟨234, true, (121189/1000000)⟩, ⟨29, true, (753/6250)⟩, ⟨279, true, (65291/200000)⟩, ⟨28, true, (298069/1000000)⟩, ⟨149, true, (3343/31250)⟩, ⟨279, false, (121071/200000)⟩, ⟨158, false, (164372971247/250000000000)⟩, ⟨489, false, (97427609931/200000000000)⟩, ⟨135, false, (412553/500000)⟩, ⟨134, false, (13149103953/15625000000)⟩, ⟨128, false, (9129332585201/11000000000000)⟩, ⟨259, false, (139671/200000)⟩, ⟨249, false, (873249/1000000)⟩, ⟨124, false, (861566765497/1000000000000)⟩, ⟨245, false, (328983325929/500000000000)⟩, ⟨239, false, (139671/200000)⟩, ⟨236, false, (54971293167/200000000000)⟩, ⟨58, false, (390288282333/500000000000)⟩, ⟨14, false, (366859/500000)⟩, ⟨45, false, (2558492253/3906250000)⟩, ⟨39, false, (773207771341/1000000000000)⟩, ⟨38, false, (2990626471309/5500000000000)⟩, ⟨35, false, (412553/500000)⟩, ⟨34, false, (374817083537/500000000000)⟩, ⟨28, false, (5326035051149/11000000000000)⟩, ⟨25, false, (626640125521/1000000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (155339775757/1000000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (541610239047/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (67179100833/125000000000)⟩, ⟨345, true, (87447/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 26, 28, 30, 31, 33, 35, 36, 41, 42, 45, 47, 48, 50, 53, 57, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 113, 114, 115, 116, 117, 118, 119] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 2, [10, 74, 18, 78, 44], ⟨246, true, (34721/250000)⟩⟩, ⟨.polynomial 3, [21, 72, 14, 74, 57], ⟨358, true, (33441/200000)⟩⟩, ⟨.polynomial 68, [16, 0, 15, 72, 57], ⟨138, true, (284491/1000000)⟩⟩, ⟨.polynomial 6, [19, 8, 15, 74, 45], ⟨48, true, (189737/1000000)⟩⟩, ⟨.polynomial 7, [37, 9, 23, 75, 46], ⟨248, true, (30453/250000)⟩⟩, ⟨.polynomial 69, [24, 35, 4, 68, 32], ⟨247, true, (75129/500000)⟩⟩, ⟨.polynomial 78, [0, 43, 24, 69, 52], ⟨479, true, (11889/125000)⟩⟩, ⟨.polynomial 8, [27, 68, 7, 76, 38], ⟨57, true, (163737/1000000)⟩⟩]
def state22 : List Endpoint := [⟨57, true, (163737/1000000)⟩, ⟨479, true, (11889/125000)⟩, ⟨247, true, (75129/500000)⟩, ⟨248, true, (30453/250000)⟩, ⟨48, true, (189737/1000000)⟩, ⟨138, true, (284491/1000000)⟩, ⟨358, true, (33441/200000)⟩, ⟨246, true, (34721/250000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 10, [92, 45, 88, 27, 59], ⟨129, true, (103337/1000000)⟩⟩, ⟨.polynomial 79, [26, 78, 32, 86, 24], ⟨237, true, (170121/1000000)⟩⟩, ⟨.polynomial 13, [28, 72, 1, 74, 54], ⟨149, true, (21617/200000)⟩⟩, ⟨.polynomial 14, [89, 24, 14, 96, 20, 93, 66], ⟨268, true, (57719/500000)⟩⟩, ⟨.polynomial 70, [31, 91, 17, 95, 7, 41, 55], ⟨46, true, (65533/500000)⟩⟩, ⟨.polynomial 71, [18, 36, 10, 94, 84, 41, 55], ⟨78, true, (18503/100000)⟩⟩, ⟨.polynomial 80, [3, 50, 5, 10, 32, 16, 60], ⟨89, true, (130841/500000)⟩⟩, ⟨.polynomial 22, [90, 0, 50, 94, 89, 1, 72], ⟨679, true, (74253/500000)⟩⟩]
def state23 : List Endpoint := [⟨679, true, (74253/500000)⟩, ⟨89, true, (130841/500000)⟩, ⟨78, true, (18503/100000)⟩, ⟨46, true, (65533/500000)⟩, ⟨268, true, (57719/500000)⟩, ⟨149, true, (21617/200000)⟩, ⟨237, true, (170121/1000000)⟩, ⟨129, true, (103337/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 24, [98, 25, 95, 27, 29, 94, 74], ⟨368, true, (154781/1000000)⟩⟩, ⟨.polynomial 81, [53, 6, 38, 29, 51, 22, 63], ⟨89, true, (54301/200000)⟩⟩, ⟨.polynomial 26, [38, 43, 16, 99, 31, 84, 68], ⟨347, true, (166239/1000000)⟩⟩, ⟨.polynomial 82, [90, 48, 15, 87, 32, 51, 75], ⟨168, true, (107543/500000)⟩⟩, ⟨.polynomial 27, [40, 79, 18, 48, 33, 44, 70], ⟨137, true, (187267/1000000)⟩⟩, ⟨.polynomial 30, [104, 100, 9], ⟨28, true, (150719/500000)⟩⟩, ⟨.polynomial 33, [104, 101, 5], ⟨38, true, (340781/1000000)⟩⟩, ⟨.polynomial 72, [15, 9, 83], ⟨58, true, (441767/1000000)⟩⟩]
def state24 : List Endpoint := [⟨58, true, (441767/1000000)⟩, ⟨38, true, (340781/1000000)⟩, ⟨28, true, (150719/500000)⟩, ⟨137, true, (187267/1000000)⟩, ⟨168, true, (107543/500000)⟩, ⟨347, true, (166239/1000000)⟩, ⟨89, true, (54301/200000)⟩, ⟨368, true, (154781/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 83, [73, 102, 55], ⟨235, false, (348271/500000)⟩⟩, ⟨.polynomial 35, [15, 102, 94], ⟨235, true, (356121/1000000)⟩⟩, ⟨.polynomial 36, [20, 103, 92], ⟨245, true, (168129/500000)⟩⟩, ⟨.polynomial 84, [73, 21, 90], ⟨127, false, (618309/1000000)⟩⟩, ⟨.polynomial 39, [104, 16, 8], ⟨128, true, (105881/250000)⟩⟩, ⟨.polynomial 40, [104, 103, 13], ⟨279, true, (167253/500000)⟩⟩, ⟨.polynomial 85, [60, 23, 14], ⟨469, true, (70413/200000)⟩⟩, ⟨.polynomial 44, [39, 89], ⟨59, true, (6423/40000)⟩⟩]
def state25 : List Endpoint := [⟨59, true, (6423/40000)⟩, ⟨469, true, (70413/200000)⟩, ⟨279, true, (167253/500000)⟩, ⟨128, true, (105881/250000)⟩, ⟨127, false, (618309/1000000)⟩, ⟨245, true, (168129/500000)⟩, ⟨235, true, (356121/1000000)⟩, ⟨235, false, (348271/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 73, [49, 70], ⟨29, true, (60697/500000)⟩⟩, ⟨.polynomial 46, [7, 80], ⟨234, true, (127073/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [91, 22, 113, 117, 46, 53, 39], ⟨146, true, (398517/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [92, 23, 114, 118, 63, 42, 94], ⟨167, true, (164707/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [90, 19, 115, 118, 56, 12], ⟨56, true, (49299/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [91, 20, 116, 119, 92, 35], ⟨356, false, (257133/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [92, 21, 117, 120, 119, 19, 63], ⟨467, true, (27379/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [93, 22, 118, 121, 40, 109, 43], ⟨156, true, (244569/1000000)⟩⟩]
def state26 : List Endpoint := [⟨156, true, (244569/1000000)⟩, ⟨467, true, (27379/250000)⟩, ⟨356, false, (257133/500000)⟩, ⟨56, true, (49299/250000)⟩, ⟨167, true, (164707/1000000)⟩, ⟨146, true, (398517/1000000)⟩, ⟨234, true, (127073/1000000)⟩, ⟨29, true, (60697/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨156, true, (244569/1000000)⟩, ⟨467, true, (27379/250000)⟩, ⟨356, false, (257133/500000)⟩, ⟨56, true, (49299/250000)⟩, ⟨167, true, (164707/1000000)⟩, ⟨146, true, (398517/1000000)⟩, ⟨234, true, (127073/1000000)⟩, ⟨29, true, (60697/500000)⟩, ⟨59, true, (6423/40000)⟩, ⟨469, true, (70413/200000)⟩, ⟨279, true, (167253/500000)⟩, ⟨128, true, (105881/250000)⟩, ⟨127, false, (618309/1000000)⟩, ⟨245, true, (168129/500000)⟩, ⟨235, true, (356121/1000000)⟩, ⟨235, false, (348271/500000)⟩, ⟨38, true, (340781/1000000)⟩, ⟨28, true, (150719/500000)⟩, ⟨137, true, (187267/1000000)⟩, ⟨347, true, (166239/1000000)⟩, ⟨89, true, (54301/200000)⟩, ⟨368, true, (154781/1000000)⟩, ⟨78, true, (18503/100000)⟩, ⟨46, true, (65533/500000)⟩, ⟨149, true, (21617/200000)⟩, ⟨237, true, (170121/1000000)⟩, ⟨57, true, (163737/1000000)⟩, ⟨247, true, (75129/500000)⟩, ⟨248, true, (30453/250000)⟩, ⟨246, true, (34721/250000)⟩, ⟨568, true, (321449/1000000)⟩, ⟨148, true, (302327/1000000)⟩, ⟨356, true, (323577/1000000)⟩, ⟨127, true, (42819/125000)⟩, ⟨259, true, (414443/1000000)⟩, ⟨14, true, (2367/6250)⟩, ⟨13, true, (19213/62500)⟩, ⟨249, true, (708297/1000000)⟩, ⟨124, true, (708297/1000000)⟩, ⟨35, true, (711199/1000000)⟩, ⟨367, true, (137577/1000000)⟩, ⟨157, true, (35311/250000)⟩, ⟨478, true, (116327/1000000)⟩, ⟨468, true, (35763/250000)⟩, ⟨17, true, (2409/12500)⟩, ⟨158, false, (164372971247/250000000000)⟩, ⟨489, false, (97427609931/200000000000)⟩, ⟨135, false, (412553/500000)⟩, ⟨134, false, (13149103953/15625000000)⟩, ⟨128, false, (9129332585201/11000000000000)⟩, ⟨259, false, (139671/200000)⟩, ⟨249, false, (873249/1000000)⟩, ⟨124, false, (861566765497/1000000000000)⟩, ⟨245, false, (328983325929/500000000000)⟩, ⟨239, false, (139671/200000)⟩, ⟨236, false, (54971293167/200000000000)⟩, ⟨58, false, (390288282333/500000000000)⟩, ⟨14, false, (366859/500000)⟩, ⟨45, false, (2558492253/3906250000)⟩, ⟨39, false, (773207771341/1000000000000)⟩, ⟨38, false, (2990626471309/5500000000000)⟩, ⟨35, false, (412553/500000)⟩, ⟨34, false, (374817083537/500000000000)⟩, ⟨28, false, (5326035051149/11000000000000)⟩, ⟨25, false, (626640125521/1000000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (155339775757/1000000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (541610239047/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (67179100833/125000000000)⟩, ⟨345, true, (87447/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 21, 22, 23, 26, 27, 29, 30, 32, 34, 35, 39, 43, 45, 46, 47, 48, 52, 54, 58, 59, 60, 62, 64, 65, 66, 68, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [58, 72, 26, 87, 85, 43, 30], ⟨678, true, (2759/20000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,8, false⟩, [58, 70, 45, 88, 18, 29, 12], ⟨278, true, (91411/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 2,9, false⟩, [17, 77, 85, 27, 56, 52], ⟨279, false, (605113/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [55, 8, 85, 32, 37, 73, 71], ⟨569, true, (241683/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [56, 73, 37, 31, 41, 28], ⟨479, true, (19061/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [56, 14, 85, 34, 95, 40, 91], ⟨16, true, (30857/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [57, 1, 16, 33, 96, 41, 92], ⟨17, true, (202447/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [57, 3, 87, 91, 20, 44], ⟨246, true, (139103/1000000)⟩⟩]
def state27 : List Endpoint := [⟨246, true, (139103/1000000)⟩, ⟨17, true, (202447/1000000)⟩, ⟨16, true, (30857/250000)⟩, ⟨479, true, (19061/200000)⟩, ⟨569, true, (241683/1000000)⟩, ⟨279, false, (605113/1000000)⟩, ⟨278, true, (91411/500000)⟩, ⟨678, true, (2759/20000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(2,5,9), 6, 4,1, true⟩, [58, 4, 88, 92, 60, 81, 32], ⟨146, false, (597017/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [21, 13, 90, 91, 15, 87, 28], ⟨346, true, (97343/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,8, true⟩, [22, 14, 91, 92, 38, 41, 52], ⟨468, true, (36441/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [58, 52, 29, 86, 88, 82, 42], ⟨478, true, (116593/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [14, 79, 52, 87, 51, 15], ⟨57, true, (82137/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [15, 80, 53, 88, 89, 13], ⟨157, true, (35543/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [5, 18, 15, 83, 52, 6], ⟨247, true, (151597/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [60, 80, 81, 1, 54, 51, 31], ⟨37, true, (371739/1000000)⟩⟩]
def state28 : List Endpoint := [⟨37, true, (371739/1000000)⟩, ⟨247, true, (151597/1000000)⟩, ⟨157, true, (35543/250000)⟩, ⟨57, true, (82137/500000)⟩, ⟨478, true, (116593/1000000)⟩, ⟨468, true, (36441/250000)⟩, ⟨346, true, (97343/500000)⟩, ⟨146, false, (597017/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [61, 81, 82, 2, 19, 10, 101], ⟨67, true, (56021/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [62, 82, 83, 3, 49, 91, 38], ⟨367, true, (138973/1000000)⟩⟩, ⟨.polynomial 74, [55, 64], ⟨289, true, (13779/31250)⟩⟩, ⟨.polynomial 48, [2, 86], ⟨35, true, (177973/250000)⟩⟩, ⟨.polynomial 49, [101, 21], ⟨124, true, (354683/500000)⟩⟩, ⟨.polynomial 50, [102, 22], ⟨249, true, (354683/500000)⟩⟩, ⟨.polynomial 52, [111, 5, 103], ⟨27, true, (149021/500000)⟩⟩, ⟨.polynomial 53, [111, 46, 13], ⟨34, true, (6543/15625)⟩⟩]
def state29 : List Endpoint := [⟨34, true, (6543/15625)⟩, ⟨27, true, (149021/500000)⟩, ⟨249, true, (354683/500000)⟩, ⟨124, true, (354683/500000)⟩, ⟨35, true, (177973/250000)⟩, ⟨289, true, (13779/31250)⟩, ⟨367, true, (138973/1000000)⟩, ⟨67, true, (56021/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨34, true, (6543/15625)⟩, ⟨27, true, (149021/500000)⟩, ⟨249, true, (354683/500000)⟩, ⟨124, true, (354683/500000)⟩, ⟨35, true, (177973/250000)⟩, ⟨289, true, (13779/31250)⟩, ⟨367, true, (138973/1000000)⟩, ⟨37, true, (371739/1000000)⟩, ⟨247, true, (151597/1000000)⟩, ⟨157, true, (35543/250000)⟩, ⟨57, true, (82137/500000)⟩, ⟨478, true, (116593/1000000)⟩, ⟨468, true, (36441/250000)⟩, ⟨146, false, (597017/1000000)⟩, ⟨17, true, (202447/1000000)⟩, ⟨16, true, (30857/250000)⟩, ⟨569, true, (241683/1000000)⟩, ⟨279, false, (605113/1000000)⟩, ⟨278, true, (91411/500000)⟩, ⟨678, true, (2759/20000)⟩, ⟨467, true, (27379/250000)⟩, ⟨356, false, (257133/500000)⟩, ⟨167, true, (164707/1000000)⟩, ⟨146, true, (398517/1000000)⟩, ⟨234, true, (127073/1000000)⟩, ⟨29, true, (60697/500000)⟩, ⟨59, true, (6423/40000)⟩, ⟨279, true, (167253/500000)⟩, ⟨235, true, (356121/1000000)⟩, ⟨38, true, (340781/1000000)⟩, ⟨28, true, (150719/500000)⟩, ⟨89, true, (54301/200000)⟩, ⟨78, true, (18503/100000)⟩, ⟨149, true, (21617/200000)⟩, ⟨158, false, (164372971247/250000000000)⟩, ⟨489, false, (97427609931/200000000000)⟩, ⟨135, false, (412553/500000)⟩, ⟨134, false, (13149103953/15625000000)⟩, ⟨128, false, (9129332585201/11000000000000)⟩, ⟨259, false, (139671/200000)⟩, ⟨249, false, (873249/1000000)⟩, ⟨124, false, (861566765497/1000000000000)⟩, ⟨245, false, (328983325929/500000000000)⟩, ⟨239, false, (139671/200000)⟩, ⟨236, false, (54971293167/200000000000)⟩, ⟨58, false, (390288282333/500000000000)⟩, ⟨14, false, (366859/500000)⟩, ⟨45, false, (2558492253/3906250000)⟩, ⟨39, false, (773207771341/1000000000000)⟩, ⟨38, false, (2990626471309/5500000000000)⟩, ⟨35, false, (412553/500000)⟩, ⟨34, false, (374817083537/500000000000)⟩, ⟨28, false, (5326035051149/11000000000000)⟩, ⟨25, false, (626640125521/1000000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (155339775757/1000000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (541610239047/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (67179100833/125000000000)⟩, ⟨345, true, (87447/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 15, 17, 18, 20, 21, 22, 23, 25, 26, 28, 29, 30, 31, 32, 34, 38, 40, 41, 44, 46, 48, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 75, [50, 7, 64], ⟨57, false, (360367/1000000)⟩⟩, ⟨.polynomial 54, [78, 16, 64], ⟨13, true, (77357/250000)⟩⟩, ⟨.polynomial 56, [78, 16, 60], ⟨14, true, (388447/1000000)⟩⟩, ⟨.polynomial 76, [13, 35, 58], ⟨58, true, (6911/15625)⟩⟩, ⟨.polynomial 58, [12, 76, 65], ⟨245, true, (337597/1000000)⟩⟩, ⟨.polynomial 59, [77, 23, 60], ⟨258, true, (184411/500000)⟩⟩, ⟨.polynomial 60, [79, 75, 22], ⟨259, true, (427683/1000000)⟩⟩, ⟨.polynomial 61, [78, 77, 29], ⟨127, true, (350707/1000000)⟩⟩]
def state30 : List Endpoint := [⟨127, true, (350707/1000000)⟩, ⟨259, true, (427683/1000000)⟩, ⟨258, true, (184411/500000)⟩, ⟨245, true, (337597/1000000)⟩, ⟨58, true, (6911/15625)⟩, ⟨14, true, (388447/1000000)⟩, ⟨13, true, (77357/250000)⟩, ⟨57, false, (360367/1000000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 62, [72, 14, 64], ⟨356, true, (324973/1000000)⟩⟩, ⟨.polynomial 63, [67, 20, 63], ⟨148, true, (302593/1000000)⟩⟩, ⟨.polynomial 64, [19, 65, 64], ⟨158, true, (82043/250000)⟩⟩, ⟨.polynomial 65, [67, 66, 30], ⟨568, true, (6479/20000)⟩⟩, ⟨.polynomial 66, [16, 87, 10, 38, 60], ⟨15, true, (29977/200000)⟩⟩, ⟨.polynomial 1, [17, 87, 90, 9, 62], ⟨56, true, (197407/1000000)⟩⟩, ⟨.polynomial 2, [9, 83, 16, 87, 53], ⟨246, true, (4357/31250)⟩⟩, ⟨.polynomial 3, [19, 81, 44, 83, 66], ⟨358, true, (167823/1000000)⟩⟩]
def state31 : List Endpoint := [⟨358, true, (167823/1000000)⟩, ⟨246, true, (4357/31250)⟩, ⟨56, true, (197407/1000000)⟩, ⟨15, true, (29977/200000)⟩, ⟨568, true, (6479/20000)⟩, ⟨158, true, (82043/250000)⟩, ⟨148, true, (302593/1000000)⟩, ⟨356, true, (324973/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 68, [14, 0, 45, 81, 66], ⟨138, true, (286629/1000000)⟩⟩, ⟨.polynomial 6, [17, 7, 14, 83, 54], ⟨48, true, (96749/500000)⟩⟩, ⟨.polynomial 7, [42, 8, 21, 84, 55], ⟨248, true, (31021/250000)⟩⟩, ⟨.polynomial 69, [22, 39, 4, 77, 32], ⟨247, true, (151843/1000000)⟩⟩, ⟨.polynomial 78, [0, 53, 22, 78, 61], ⟨479, true, (95619/1000000)⟩⟩, ⟨.polynomial 8, [25, 77, 7, 85, 42], ⟨57, true, (164437/1000000)⟩⟩, ⟨.polynomial 10, [101, 55, 97, 25, 68], ⟨129, true, (103613/1000000)⟩⟩, ⟨.polynomial 79, [24, 87, 30, 95, 22], ⟨237, true, (3457/20000)⟩⟩]
def state32 : List Endpoint := [⟨237, true, (3457/20000)⟩, ⟨129, true, (103613/1000000)⟩, ⟨57, true, (164437/1000000)⟩, ⟨479, true, (95619/1000000)⟩, ⟨247, true, (151843/1000000)⟩, ⟨248, true, (31021/250000)⟩, ⟨48, true, (96749/500000)⟩, ⟨138, true, (286629/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 13, [26, 81, 1, 83, 63], ⟨149, true, (13533/125000)⟩⟩, ⟨.polynomial 14, [98, 54, 13, 105, 19, 102, 75], ⟨268, true, (58247/500000)⟩⟩, ⟨.polynomial 70, [29, 100, 16, 104, 7, 41, 64], ⟨46, true, (2637/20000)⟩⟩, ⟨.polynomial 71, [17, 34, 10, 103, 93, 41, 64], ⟨78, true, (93857/500000)⟩⟩, ⟨.polynomial 22, [98, 59, 55, 102, 97, 0, 80], ⟨679, true, (30491/200000)⟩⟩, ⟨.polynomial 24, [106, 23, 103, 57, 58, 102, 82], ⟨368, true, (39541/250000)⟩⟩, ⟨.polynomial 81, [60, 5, 35, 27, 55, 20, 71], ⟨89, true, (27931/100000)⟩⟩, ⟨.polynomial 26, [35, 42, 15, 107, 60, 92, 76], ⟨347, true, (16693/100000)⟩⟩]
def state33 : List Endpoint := [⟨347, true, (16693/100000)⟩, ⟨89, true, (27931/100000)⟩, ⟨368, true, (39541/250000)⟩, ⟨679, true, (30491/200000)⟩, ⟨78, true, (93857/500000)⟩, ⟨46, true, (2637/20000)⟩, ⟨268, true, (58247/500000)⟩, ⟨149, true, (13533/125000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 82, [98, 47, 14, 95, 61, 55, 83], ⟨168, true, (110241/500000)⟩⟩, ⟨.polynomial 27, [37, 87, 17, 47, 62, 42, 78], ⟨137, true, (190411/1000000)⟩⟩, ⟨.polynomial 30, [112, 108, 8], ⟨28, true, (151247/500000)⟩⟩, ⟨.polynomial 33, [112, 109, 5], ⟨38, true, (86041/250000)⟩⟩, ⟨.polynomial 72, [14, 8, 91], ⟨58, true, (445151/1000000)⟩⟩, ⟨.polynomial 83, [81, 110, 58], ⟨235, false, (696123/1000000)⟩⟩, ⟨.polynomial 35, [14, 110, 102], ⟨235, true, (7177/20000)⟩⟩, ⟨.polynomial 36, [19, 111, 100], ⟨245, true, (337843/1000000)⟩⟩]
def state34 : List Endpoint := [⟨245, true, (337843/1000000)⟩, ⟨235, true, (7177/20000)⟩, ⟨235, false, (696123/1000000)⟩, ⟨58, true, (445151/1000000)⟩, ⟨38, true, (86041/250000)⟩, ⟨28, true, (151247/500000)⟩, ⟨137, true, (190411/1000000)⟩, ⟨168, true, (110241/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨245, true, (337843/1000000)⟩, ⟨235, true, (7177/20000)⟩, ⟨235, false, (696123/1000000)⟩, ⟨58, true, (445151/1000000)⟩, ⟨38, true, (86041/250000)⟩, ⟨28, true, (151247/500000)⟩, ⟨137, true, (190411/1000000)⟩, ⟨168, true, (110241/500000)⟩, ⟨347, true, (16693/100000)⟩, ⟨89, true, (27931/100000)⟩, ⟨368, true, (39541/250000)⟩, ⟨679, true, (30491/200000)⟩, ⟨78, true, (93857/500000)⟩, ⟨46, true, (2637/20000)⟩, ⟨268, true, (58247/500000)⟩, ⟨149, true, (13533/125000)⟩, ⟨237, true, (3457/20000)⟩, ⟨57, true, (164437/1000000)⟩, ⟨479, true, (95619/1000000)⟩, ⟨247, true, (151843/1000000)⟩, ⟨248, true, (31021/250000)⟩, ⟨358, true, (167823/1000000)⟩, ⟨246, true, (4357/31250)⟩, ⟨15, true, (29977/200000)⟩, ⟨568, true, (6479/20000)⟩, ⟨158, true, (82043/250000)⟩, ⟨148, true, (302593/1000000)⟩, ⟨356, true, (324973/1000000)⟩, ⟨127, true, (350707/1000000)⟩, ⟨259, true, (427683/1000000)⟩, ⟨14, true, (388447/1000000)⟩, ⟨13, true, (77357/250000)⟩, ⟨27, true, (149021/500000)⟩, ⟨249, true, (354683/500000)⟩, ⟨124, true, (354683/500000)⟩, ⟨35, true, (177973/250000)⟩, ⟨367, true, (138973/1000000)⟩, ⟨157, true, (35543/250000)⟩, ⟨478, true, (116593/1000000)⟩, ⟨468, true, (36441/250000)⟩, ⟨17, true, (202447/1000000)⟩, ⟨279, false, (605113/1000000)⟩, ⟨467, true, (27379/250000)⟩, ⟨158, false, (164372971247/250000000000)⟩, ⟨489, false, (97427609931/200000000000)⟩, ⟨135, false, (412553/500000)⟩, ⟨134, false, (13149103953/15625000000)⟩, ⟨128, false, (9129332585201/11000000000000)⟩, ⟨259, false, (139671/200000)⟩, ⟨249, false, (873249/1000000)⟩, ⟨124, false, (861566765497/1000000000000)⟩, ⟨245, false, (328983325929/500000000000)⟩, ⟨239, false, (139671/200000)⟩, ⟨58, false, (390288282333/500000000000)⟩, ⟨14, false, (366859/500000)⟩, ⟨45, false, (2558492253/3906250000)⟩, ⟨38, false, (2990626471309/5500000000000)⟩, ⟨35, false, (412553/500000)⟩, ⟨34, false, (374817083537/500000000000)⟩, ⟨28, false, (5326035051149/11000000000000)⟩, ⟨25, false, (626640125521/1000000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (155339775757/1000000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (541610239047/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (67179100833/125000000000)⟩, ⟨345, true, (87447/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 24, 25, 27, 28, 29, 30, 31, 32, 33, 37, 38, 41, 42, 43, 44, 46, 49, 51, 52, 54, 57, 60, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 84, [50, 19, 65], ⟨127, false, (154181/250000)⟩⟩, ⟨.polynomial 39, [79, 15, 8], ⟨128, true, (53747/125000)⟩⟩, ⟨.polynomial 40, [79, 78, 13], ⟨279, true, (67691/200000)⟩⟩, ⟨.polynomial 85, [45, 21, 14], ⟨469, true, (35759/100000)⟩⟩, ⟨.polynomial 73, [36, 45], ⟨29, true, (121747/1000000)⟩⟩, ⟨.polynomial 46, [6, 56], ⟨234, true, (128047/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [65, 20, 87, 91, 36, 40, 32], ⟨146, true, (20069/50000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [66, 21, 88, 92, 47, 35, 68], ⟨167, true, (168831/1000000)⟩⟩]
def state35 : List Endpoint := [⟨167, true, (168831/1000000)⟩, ⟨146, true, (20069/50000)⟩, ⟨234, true, (128047/1000000)⟩, ⟨29, true, (121747/1000000)⟩, ⟨469, true, (35759/100000)⟩, ⟨279, true, (67691/200000)⟩, ⟨128, true, (53747/125000)⟩, ⟨127, false, (154181/250000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [64, 18, 89, 92, 43, 11], ⟨56, true, (98947/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [65, 19, 90, 93, 66, 30], ⟨356, false, (6427/12500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [66, 20, 91, 94, 93, 18, 48], ⟨467, true, (109679/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [67, 21, 92, 95, 34, 83, 36], ⟨156, true, (15461/62500)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [67, 80, 29, 95, 93, 51, 36], ⟨678, true, (139039/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,8, false⟩, [67, 78, 53, 96, 18, 33, 11], ⟨278, true, (18547/100000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 2,9, false⟩, [16, 85, 93, 30, 66, 62], ⟨279, false, (605057/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [65, 8, 93, 37, 44, 81, 79], ⟨569, true, (248919/1000000)⟩⟩]
def state36 : List Endpoint := [⟨569, true, (248919/1000000)⟩, ⟨279, false, (605057/1000000)⟩, ⟨278, true, (18547/100000)⟩, ⟨678, true, (139039/1000000)⟩, ⟨156, true, (15461/62500)⟩, ⟨467, true, (109679/1000000)⟩, ⟨356, false, (6427/12500)⟩, ⟨56, true, (98947/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [66, 81, 44, 35, 49, 31], ⟨479, true, (95651/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [66, 13, 93, 39, 103, 47, 99], ⟨16, true, (7779/62500)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [67, 1, 15, 37, 104, 48, 100], ⟨17, true, (207509/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [67, 3, 95, 99, 19, 52], ⟨246, true, (2179/15625)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,1, true⟩, [68, 4, 96, 100, 70, 89, 35], ⟨146, false, (596993/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [20, 13, 98, 99, 15, 95, 29], ⟨346, true, (48911/250000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,8, true⟩, [21, 14, 99, 100, 42, 48, 60], ⟨468, true, (146691/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [68, 60, 29, 94, 96, 90, 49], ⟨478, true, (116623/1000000)⟩⟩]
def state37 : List Endpoint := [⟨478, true, (116623/1000000)⟩, ⟨468, true, (146691/1000000)⟩, ⟨346, true, (48911/250000)⟩, ⟨146, false, (596993/1000000)⟩, ⟨246, true, (2179/15625)⟩, ⟨17, true, (207509/1000000)⟩, ⟨16, true, (7779/62500)⟩, ⟨479, true, (95651/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨478, true, (116623/1000000)⟩, ⟨468, true, (146691/1000000)⟩, ⟨346, true, (48911/250000)⟩, ⟨146, false, (596993/1000000)⟩, ⟨246, true, (2179/15625)⟩, ⟨17, true, (207509/1000000)⟩, ⟨16, true, (7779/62500)⟩, ⟨569, true, (248919/1000000)⟩, ⟨279, false, (605057/1000000)⟩, ⟨278, true, (18547/100000)⟩, ⟨678, true, (139039/1000000)⟩, ⟨156, true, (15461/62500)⟩, ⟨467, true, (109679/1000000)⟩, ⟨356, false, (6427/12500)⟩, ⟨56, true, (98947/500000)⟩, ⟨167, true, (168831/1000000)⟩, ⟨146, true, (20069/50000)⟩, ⟨234, true, (128047/1000000)⟩, ⟨29, true, (121747/1000000)⟩, ⟨279, true, (67691/200000)⟩, ⟨235, true, (7177/20000)⟩, ⟨38, true, (86041/250000)⟩, ⟨28, true, (151247/500000)⟩, ⟨89, true, (27931/100000)⟩, ⟨368, true, (39541/250000)⟩, ⟨78, true, (93857/500000)⟩, ⟨46, true, (2637/20000)⟩, ⟨149, true, (13533/125000)⟩, ⟨356, true, (324973/1000000)⟩, ⟨13, true, (77357/250000)⟩, ⟨249, true, (354683/500000)⟩, ⟨124, true, (354683/500000)⟩, ⟨35, true, (177973/250000)⟩, ⟨367, true, (138973/1000000)⟩, ⟨158, false, (164372971247/250000000000)⟩, ⟨489, false, (97427609931/200000000000)⟩, ⟨135, false, (412553/500000)⟩, ⟨134, false, (13149103953/15625000000)⟩, ⟨128, false, (9129332585201/11000000000000)⟩, ⟨259, false, (139671/200000)⟩, ⟨249, false, (873249/1000000)⟩, ⟨124, false, (861566765497/1000000000000)⟩, ⟨245, false, (328983325929/500000000000)⟩, ⟨58, false, (390288282333/500000000000)⟩, ⟨14, false, (366859/500000)⟩, ⟨45, false, (2558492253/3906250000)⟩, ⟨38, false, (2990626471309/5500000000000)⟩, ⟨35, false, (412553/500000)⟩, ⟨34, false, (374817083537/500000000000)⟩, ⟨28, false, (5326035051149/11000000000000)⟩, ⟨25, false, (626640125521/1000000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (155339775757/1000000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (541610239047/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (67179100833/125000000000)⟩, ⟨345, true, (87447/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 25, 28, 29, 33, 34, 36, 37, 39, 51, 55, 57, 58, 59, 60, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [13, 53, 33, 61, 32, 14], ⟨57, true, (164559/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [14, 54, 34, 62, 63, 12], ⟨157, true, (142709/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [5, 17, 14, 57, 33, 6], ⟨247, true, (9503/62500)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [37, 54, 55, 1, 35, 32, 24], ⟨37, true, (186947/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [38, 55, 56, 2, 18, 10, 75], ⟨67, true, (112287/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [39, 56, 57, 3, 33, 65, 29], ⟨367, true, (27991/200000)⟩⟩, ⟨.polynomial 74, [36, 41], ⟨289, true, (441593/1000000)⟩⟩, ⟨.polynomial 48, [2, 60], ⟨35, true, (712137/1000000)⟩⟩]
def state38 : List Endpoint := [⟨35, true, (712137/1000000)⟩, ⟨289, true, (441593/1000000)⟩, ⟨367, true, (27991/200000)⟩, ⟨67, true, (112287/1000000)⟩, ⟨37, true, (186947/500000)⟩, ⟨247, true, (9503/62500)⟩, ⟨157, true, (142709/1000000)⟩, ⟨57, true, (164559/1000000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 49, [75, 20], ⟨124, true, (709529/1000000)⟩⟩, ⟨.polynomial 50, [76, 21], ⟨249, true, (709529/1000000)⟩⟩, ⟨.polynomial 52, [85, 5, 77], ⟨27, true, (298287/1000000)⟩⟩, ⟨.polynomial 53, [85, 37, 13], ⟨34, true, (210247/500000)⟩⟩, ⟨.polynomial 75, [59, 8, 73], ⟨57, false, (89553/250000)⟩⟩, ⟨.polynomial 54, [87, 19, 73], ⟨13, true, (4851/15625)⟩⟩, ⟨.polynomial 56, [87, 19, 69], ⟨14, true, (393509/1000000)⟩⟩, ⟨.polynomial 76, [14, 40, 67], ⟨58, true, (445273/1000000)⟩⟩]
def state39 : List Endpoint := [⟨58, true, (445273/1000000)⟩, ⟨14, true, (393509/1000000)⟩, ⟨13, true, (4851/15625)⟩, ⟨57, false, (89553/250000)⟩, ⟨34, true, (210247/500000)⟩, ⟨27, true, (298287/1000000)⟩, ⟨249, true, (709529/1000000)⟩, ⟨124, true, (709529/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 58, [13, 85, 74], ⟨245, true, (5282/15625)⟩⟩, ⟨.polynomial 59, [86, 26, 69], ⟨258, true, (37147/100000)⟩⟩, ⟨.polynomial 60, [88, 84, 25], ⟨259, true, (434919/1000000)⟩⟩, ⟨.polynomial 61, [87, 86, 34], ⟨127, true, (354831/1000000)⟩⟩, ⟨.polynomial 62, [81, 14, 73], ⟨356, true, (65191/200000)⟩⟩, ⟨.polynomial 86, [79, 33, 74], ⟨456, true, (295679/1000000)⟩⟩, ⟨.polynomial 63, [77, 22, 73], ⟨148, true, (302623/1000000)⟩⟩, ⟨.polynomial 65, [76, 75, 33], ⟨568, true, (325039/1000000)⟩⟩]
def state40 : List Endpoint := [⟨568, true, (325039/1000000)⟩, ⟨148, true, (302623/1000000)⟩, ⟨456, true, (295679/1000000)⟩, ⟨356, true, (65191/200000)⟩, ⟨127, true, (354831/1000000)⟩, ⟨259, true, (434919/1000000)⟩, ⟨258, true, (37147/100000)⟩, ⟨245, true, (5282/15625)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 1, [16, 95, 98, 8, 70], ⟨56, true, (49489/250000)⟩⟩, ⟨.polynomial 2, [8, 91, 15, 95, 64], ⟨246, true, (27901/200000)⟩⟩, ⟨.polynomial 3, [18, 89, 47, 91, 74], ⟨358, true, (168643/1000000)⟩⟩, ⟨.polynomial 68, [13, 0, 48, 89, 74], ⟨138, true, (289369/1000000)⟩⟩, ⟨.polynomial 6, [16, 5, 13, 91, 65], ⟨48, true, (97349/500000)⟩⟩, ⟨.polynomial 7, [46, 6, 20, 92, 66], ⟨248, true, (124457/1000000)⟩⟩, ⟨.polynomial 69, [21, 42, 4, 85, 33], ⟨247, true, (76043/500000)⟩⟩, ⟨.polynomial 78, [0, 58, 21, 86, 72], ⟨479, true, (95699/1000000)⟩⟩]
def state41 : List Endpoint := [⟨479, true, (95699/1000000)⟩, ⟨247, true, (76043/500000)⟩, ⟨248, true, (124457/1000000)⟩, ⟨48, true, (97349/500000)⟩, ⟨138, true, (289369/1000000)⟩, ⟨358, true, (168643/1000000)⟩, ⟨246, true, (27901/200000)⟩, ⟨56, true, (49489/250000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 8, [24, 85, 7, 93, 45], ⟨57, true, (32923/200000)⟩⟩, ⟨.polynomial 10, [109, 60, 105, 24, 77], ⟨129, true, (12957/125000)⟩⟩, ⟨.polynomial 79, [23, 95, 30, 103, 21], ⟨237, true, (174513/1000000)⟩⟩, ⟨.polynomial 13, [25, 89, 1, 91, 74], ⟨149, true, (108291/1000000)⟩⟩, ⟨.polynomial 14, [106, 57, 12, 113, 18, 110, 83], ⟨268, true, (117297/1000000)⟩⟩, ⟨.polynomial 70, [28, 108, 14, 112, 7, 43, 75], ⟨46, true, (66041/500000)⟩⟩, ⟨.polynomial 71, [15, 34, 10, 111, 101, 43, 75], ⟨78, true, (47341/250000)⟩⟩, ⟨.polynomial 22, [106, 62, 58, 110, 105, 0, 88], ⟨679, true, (155029/1000000)⟩⟩]
def state42 : List Endpoint := [⟨679, true, (155029/1000000)⟩, ⟨78, true, (47341/250000)⟩, ⟨46, true, (66041/500000)⟩, ⟨268, true, (117297/1000000)⟩, ⟨149, true, (108291/1000000)⟩, ⟨237, true, (174513/1000000)⟩, ⟨129, true, (12957/125000)⟩, ⟨57, true, (32923/200000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨679, true, (155029/1000000)⟩, ⟨78, true, (47341/250000)⟩, ⟨46, true, (66041/500000)⟩, ⟨268, true, (117297/1000000)⟩, ⟨149, true, (108291/1000000)⟩, ⟨237, true, (174513/1000000)⟩, ⟨129, true, (12957/125000)⟩, ⟨57, true, (32923/200000)⟩, ⟨479, true, (95699/1000000)⟩, ⟨247, true, (76043/500000)⟩, ⟨248, true, (124457/1000000)⟩, ⟨48, true, (97349/500000)⟩, ⟨358, true, (168643/1000000)⟩, ⟨246, true, (27901/200000)⟩, ⟨568, true, (325039/1000000)⟩, ⟨148, true, (302623/1000000)⟩, ⟨456, true, (295679/1000000)⟩, ⟨356, true, (65191/200000)⟩, ⟨127, true, (354831/1000000)⟩, ⟨259, true, (434919/1000000)⟩, ⟨258, true, (37147/100000)⟩, ⟨14, true, (393509/1000000)⟩, ⟨13, true, (4851/15625)⟩, ⟨27, true, (298287/1000000)⟩, ⟨249, true, (709529/1000000)⟩, ⟨124, true, (709529/1000000)⟩, ⟨35, true, (712137/1000000)⟩, ⟨289, true, (441593/1000000)⟩, ⟨367, true, (27991/200000)⟩, ⟨157, true, (142709/1000000)⟩, ⟨478, true, (116623/1000000)⟩, ⟨468, true, (146691/1000000)⟩, ⟨17, true, (207509/1000000)⟩, ⟨16, true, (7779/62500)⟩, ⟨279, false, (605057/1000000)⟩, ⟨467, true, (109679/1000000)⟩, ⟨146, true, (20069/50000)⟩, ⟨29, true, (121747/1000000)⟩, ⟨235, true, (7177/20000)⟩, ⟨38, true, (86041/250000)⟩, ⟨28, true, (151247/500000)⟩, ⟨158, false, (164372971247/250000000000)⟩, ⟨489, false, (97427609931/200000000000)⟩, ⟨135, false, (412553/500000)⟩, ⟨134, false, (13149103953/15625000000)⟩, ⟨128, false, (9129332585201/11000000000000)⟩, ⟨259, false, (139671/200000)⟩, ⟨249, false, (873249/1000000)⟩, ⟨124, false, (861566765497/1000000000000)⟩, ⟨245, false, (328983325929/500000000000)⟩, ⟨58, false, (390288282333/500000000000)⟩, ⟨14, false, (366859/500000)⟩, ⟨45, false, (2558492253/3906250000)⟩, ⟨38, false, (2990626471309/5500000000000)⟩, ⟨35, false, (412553/500000)⟩, ⟨34, false, (374817083537/500000000000)⟩, ⟨28, false, (5326035051149/11000000000000)⟩, ⟨25, false, (626640125521/1000000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (155339775757/1000000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (541610239047/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (67179100833/125000000000)⟩, ⟨345, true, (87447/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 17, 18, 19, 20, 21, 22, 25, 26, 29, 30, 31, 32, 33, 34, 38, 40, 41, 45, 46, 48, 52, 56, 58, 60, 61, 62, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.polynomial 24, [81, 20, 78, 38, 39, 77, 57], ⟨368, true, (19933/125000)⟩⟩, ⟨.polynomial 87, [67, 74, 37, 20, 17, 7, 48], ⟨156, true, (251547/1000000)⟩⟩, ⟨.polynomial 81, [42, 6, 29, 23, 39, 17, 50], ⟨89, true, (11299/40000)⟩⟩, ⟨.polynomial 26, [29, 33, 15, 83, 42, 68, 53], ⟨347, true, (83747/500000)⟩⟩, ⟨.polynomial 82, [74, 37, 15, 71, 43, 40, 59], ⟨168, true, (3498/15625)⟩⟩, ⟨.polynomial 27, [31, 63, 17, 37, 44, 34, 55], ⟨137, true, (192599/1000000)⟩⟩, ⟨.polynomial 30, [88, 84, 9], ⟨28, true, (303297/1000000)⟩⟩, ⟨.polynomial 33, [88, 85, 6], ⟨38, true, (43183/125000)⟩⟩]
def state43 : List Endpoint := [⟨38, true, (43183/125000)⟩, ⟨28, true, (303297/1000000)⟩, ⟨137, true, (192599/1000000)⟩, ⟨168, true, (3498/15625)⟩, ⟨347, true, (83747/500000)⟩, ⟨89, true, (11299/40000)⟩, ⟨156, true, (251547/1000000)⟩, ⟨368, true, (19933/125000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 72, [15, 9, 67], ⟨58, true, (446979/1000000)⟩⟩, ⟨.polynomial 35, [14, 85, 77], ⟨235, true, (360513/1000000)⟩⟩, ⟨.polynomial 36, [19, 86, 75], ⟨245, true, (169043/500000)⟩⟩, ⟨.polynomial 84, [59, 20, 73], ⟨127, false, (616481/1000000)⟩⟩, ⟨.polynomial 39, [87, 15, 7], ⟨128, true, (434169/1000000)⟩⟩, ⟨.polynomial 40, [87, 86, 13], ⟨279, true, (341029/1000000)⟩⟩, ⟨.polynomial 85, [49, 22, 14], ⟨469, true, (360407/1000000)⟩⟩, ⟨.polynomial 73, [38, 49], ⟨29, true, (15233/125000)⟩⟩]
def state44 : List Endpoint := [⟨29, true, (15233/125000)⟩, ⟨469, true, (360407/1000000)⟩, ⟨279, true, (341029/1000000)⟩, ⟨128, true, (434169/1000000)⟩, ⟨127, false, (616481/1000000)⟩, ⟨245, true, (169043/500000)⟩, ⟨235, true, (360513/1000000)⟩, ⟨58, true, (446979/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 46, [6, 65], ⟨234, true, (402/3125)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [73, 20, 95, 99, 38, 42, 32], ⟨146, true, (402797/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [74, 21, 96, 100, 50, 36, 76], ⟨167, true, (171031/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [72, 18, 97, 100, 45, 10], ⟨56, true, (24781/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [73, 19, 98, 101, 74, 32], ⟨356, false, (25701/50000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [74, 20, 99, 102, 101, 17, 51], ⟨467, true, (109781/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [74, 87, 29, 102, 100, 53, 36], ⟨678, true, (139441/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,8, false⟩, [74, 85, 55, 103, 16, 33, 10], ⟨278, true, (186381/1000000)⟩⟩]
def state45 : List Endpoint := [⟨278, true, (186381/1000000)⟩, ⟨678, true, (139441/1000000)⟩, ⟨467, true, (109781/1000000)⟩, ⟨356, false, (25701/50000)⟩, ⟨56, true, (24781/125000)⟩, ⟨167, true, (171031/1000000)⟩, ⟨146, true, (402797/1000000)⟩, ⟨234, true, (402/3125)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [72, 6, 99, 37, 43, 87, 85], ⟨569, true, (63213/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [73, 87, 43, 34, 49, 29], ⟨479, true, (11963/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [73, 11, 99, 39, 109, 47, 105], ⟨16, true, (125003/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [74, 1, 13, 36, 110, 48, 106], ⟨17, true, (210357/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [74, 3, 101, 105, 17, 52], ⟨246, true, (13951/100000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,1, true⟩, [75, 4, 102, 106, 77, 95, 33], ⟨146, false, (59699/100000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [18, 11, 104, 105, 13, 101, 26], ⟨346, true, (19617/100000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,8, true⟩, [19, 12, 105, 106, 41, 46, 61], ⟨468, true, (29371/200000)⟩⟩]
def state46 : List Endpoint := [⟨468, true, (29371/200000)⟩, ⟨346, true, (19617/100000)⟩, ⟨146, false, (59699/100000)⟩, ⟨246, true, (13951/100000)⟩, ⟨17, true, (210357/1000000)⟩, ⟨16, true, (125003/1000000)⟩, ⟨479, true, (11963/125000)⟩, ⟨569, true, (63213/250000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨468, true, (29371/200000)⟩, ⟨346, true, (19617/100000)⟩, ⟨146, false, (59699/100000)⟩, ⟨246, true, (13951/100000)⟩, ⟨17, true, (210357/1000000)⟩, ⟨16, true, (125003/1000000)⟩, ⟨569, true, (63213/250000)⟩, ⟨278, true, (186381/1000000)⟩, ⟨678, true, (139441/1000000)⟩, ⟨467, true, (109781/1000000)⟩, ⟨356, false, (25701/50000)⟩, ⟨56, true, (24781/125000)⟩, ⟨167, true, (171031/1000000)⟩, ⟨146, true, (402797/1000000)⟩, ⟨234, true, (402/3125)⟩, ⟨29, true, (15233/125000)⟩, ⟨279, true, (341029/1000000)⟩, ⟨235, true, (360513/1000000)⟩, ⟨38, true, (43183/125000)⟩, ⟨28, true, (303297/1000000)⟩, ⟨137, true, (192599/1000000)⟩, ⟨89, true, (11299/40000)⟩, ⟨156, true, (251547/1000000)⟩, ⟨368, true, (19933/125000)⟩, ⟨78, true, (47341/250000)⟩, ⟨46, true, (66041/500000)⟩, ⟨149, true, (108291/1000000)⟩, ⟨148, true, (302623/1000000)⟩, ⟨356, true, (65191/200000)⟩, ⟨13, true, (4851/15625)⟩, ⟨249, true, (709529/1000000)⟩, ⟨124, true, (709529/1000000)⟩, ⟨35, true, (712137/1000000)⟩, ⟨367, true, (27991/200000)⟩, ⟨157, true, (142709/1000000)⟩, ⟨158, false, (164372971247/250000000000)⟩, ⟨489, false, (97427609931/200000000000)⟩, ⟨135, false, (412553/500000)⟩, ⟨134, false, (13149103953/15625000000)⟩, ⟨128, false, (9129332585201/11000000000000)⟩, ⟨259, false, (139671/200000)⟩, ⟨249, false, (873249/1000000)⟩, ⟨124, false, (861566765497/1000000000000)⟩, ⟨245, false, (328983325929/500000000000)⟩, ⟨58, false, (390288282333/500000000000)⟩, ⟨14, false, (366859/500000)⟩, ⟨45, false, (2558492253/3906250000)⟩, ⟨38, false, (2990626471309/5500000000000)⟩, ⟨35, false, (412553/500000)⟩, ⟨34, false, (374817083537/500000000000)⟩, ⟨28, false, (5326035051149/11000000000000)⟩, ⟨25, false, (626640125521/1000000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (155339775757/1000000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (541610239047/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (67179100833/125000000000)⟩, ⟨345, true, (87447/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 22, 24, 25, 26, 29, 30, 31, 33, 34, 36, 47, 49, 54, 56, 57, 58, 60, 61, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [37, 34, 20, 62, 64, 58, 27], ⟨478, true, (116627/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [11, 55, 34, 63, 33, 12], ⟨57, true, (164713/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [12, 56, 35, 64, 65, 24], ⟨157, true, (143503/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [5, 15, 12, 59, 34, 6], ⟨247, true, (9513/62500)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [39, 56, 57, 1, 36, 33, 22], ⟨37, true, (187459/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [40, 57, 58, 2, 16, 10, 77], ⟨67, true, (112413/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [41, 58, 59, 3, 34, 67, 29], ⟨367, true, (140457/1000000)⟩⟩, ⟨.polynomial 74, [37, 43], ⟨289, true, (88339/200000)⟩⟩]
def state47 : List Endpoint := [⟨289, true, (88339/200000)⟩, ⟨367, true, (140457/1000000)⟩, ⟨67, true, (112413/1000000)⟩, ⟨37, true, (187459/500000)⟩, ⟨247, true, (9513/62500)⟩, ⟨157, true, (143503/1000000)⟩, ⟨57, true, (164713/1000000)⟩, ⟨478, true, (116627/1000000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 48, [2, 62], ⟨35, true, (712263/1000000)⟩⟩, ⟨.polynomial 49, [77, 18], ⟨124, true, (709631/1000000)⟩⟩, ⟨.polynomial 50, [78, 19], ⟨249, true, (709631/1000000)⟩⟩, ⟨.polynomial 52, [87, 5, 79], ⟨27, true, (298413/1000000)⟩⟩, ⟨.polynomial 53, [87, 37, 13], ⟨34, true, (105313/250000)⟩⟩, ⟨.polynomial 75, [61, 8, 75], ⟨57, false, (89297/250000)⟩⟩, ⟨.polynomial 54, [89, 19, 75], ⟨13, true, (311003/1000000)⟩⟩, ⟨.polynomial 56, [89, 19, 71], ⟨14, true, (396357/1000000)⟩⟩]
def state48 : List Endpoint := [⟨14, true, (396357/1000000)⟩, ⟨13, true, (311003/1000000)⟩, ⟨57, false, (89297/250000)⟩, ⟨34, true, (105313/250000)⟩, ⟨27, true, (298413/1000000)⟩, ⟨249, true, (709631/1000000)⟩, ⟨124, true, (709631/1000000)⟩, ⟨35, true, (712263/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 76, [14, 40, 69], ⟨58, true, (447077/1000000)⟩⟩, ⟨.polynomial 58, [13, 87, 76], ⟨245, true, (10569/31250)⟩⟩, ⟨.polynomial 59, [88, 25, 71], ⟨258, true, (372381/1000000)⟩⟩, ⟨.polynomial 60, [90, 86, 25], ⟨259, true, (109713/250000)⟩⟩, ⟨.polynomial 61, [89, 88, 32], ⟨127, true, (357031/1000000)⟩⟩, ⟨.polynomial 62, [83, 14, 75], ⟨356, true, (326457/1000000)⟩⟩, ⟨.polynomial 86, [81, 31, 76], ⟨456, true, (295781/1000000)⟩⟩, ⟨.polynomial 63, [79, 22, 75], ⟨148, true, (302627/1000000)⟩⟩]
def state49 : List Endpoint := [⟨148, true, (302627/1000000)⟩, ⟨456, true, (295781/1000000)⟩, ⟨356, true, (326457/1000000)⟩, ⟨127, true, (357031/1000000)⟩, ⟨259, true, (109713/250000)⟩, ⟨258, true, (372381/1000000)⟩, ⟨245, true, (10569/31250)⟩, ⟨58, true, (447077/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 65, [78, 77, 32], ⟨568, true, (325441/1000000)⟩⟩, ⟨.polynomial 1, [16, 97, 100, 8, 72], ⟨56, true, (198287/1000000)⟩⟩, ⟨.polynomial 2, [8, 93, 15, 97, 66], ⟨246, true, (6977/50000)⟩⟩, ⟨.polynomial 3, [18, 91, 45, 93, 76], ⟨358, true, (84481/500000)⟩⟩, ⟨.polynomial 68, [13, 0, 46, 91, 76], ⟨138, true, (290453/1000000)⟩⟩, ⟨.polynomial 6, [16, 5, 13, 93, 67], ⟨48, true, (24411/125000)⟩⟩, ⟨.polynomial 7, [44, 6, 20, 94, 68], ⟨248, true, (62341/500000)⟩⟩, ⟨.polynomial 69, [21, 40, 4, 87, 33], ⟨247, true, (19029/125000)⟩⟩]
def state50 : List Endpoint := [⟨247, true, (19029/125000)⟩, ⟨248, true, (62341/500000)⟩, ⟨48, true, (24411/125000)⟩, ⟨138, true, (290453/1000000)⟩, ⟨358, true, (84481/500000)⟩, ⟨246, true, (6977/50000)⟩, ⟨56, true, (198287/1000000)⟩, ⟨568, true, (325441/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 78, [0, 58, 21, 88, 74], ⟨479, true, (95733/1000000)⟩⟩, ⟨.polynomial 8, [24, 87, 7, 95, 43], ⟨57, true, (82371/500000)⟩⟩, ⟨.polynomial 10, [111, 60, 107, 24, 79], ⟨129, true, (12959/125000)⟩⟩, ⟨.polynomial 79, [23, 97, 30, 105, 21], ⟨237, true, (175313/1000000)⟩⟩, ⟨.polynomial 13, [25, 91, 1, 93, 76], ⟨149, true, (108307/1000000)⟩⟩, ⟨.polynomial 14, [108, 55, 12, 115, 18, 112, 85], ⟨268, true, (117591/1000000)⟩⟩, ⟨.polynomial 70, [28, 110, 14, 114, 7, 43, 77], ⟨46, true, (132209/1000000)⟩⟩, ⟨.polynomial 71, [15, 34, 10, 113, 103, 43, 77], ⟨78, true, (190169/1000000)⟩⟩]
def state51 : List Endpoint := [⟨78, true, (190169/1000000)⟩, ⟨46, true, (132209/1000000)⟩, ⟨268, true, (117591/1000000)⟩, ⟨149, true, (108307/1000000)⟩, ⟨237, true, (175313/1000000)⟩, ⟨129, true, (12959/125000)⟩, ⟨57, true, (82371/500000)⟩, ⟨479, true, (95733/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨78, true, (190169/1000000)⟩, ⟨46, true, (132209/1000000)⟩, ⟨268, true, (117591/1000000)⟩, ⟨149, true, (108307/1000000)⟩, ⟨237, true, (175313/1000000)⟩, ⟨129, true, (12959/125000)⟩, ⟨57, true, (82371/500000)⟩, ⟨479, true, (95733/1000000)⟩, ⟨247, true, (19029/125000)⟩, ⟨248, true, (62341/500000)⟩, ⟨48, true, (24411/125000)⟩, ⟨358, true, (84481/500000)⟩, ⟨246, true, (6977/50000)⟩, ⟨56, true, (198287/1000000)⟩, ⟨568, true, (325441/1000000)⟩, ⟨148, true, (302627/1000000)⟩, ⟨456, true, (295781/1000000)⟩, ⟨356, true, (326457/1000000)⟩, ⟨127, true, (357031/1000000)⟩, ⟨259, true, (109713/250000)⟩, ⟨258, true, (372381/1000000)⟩, ⟨14, true, (396357/1000000)⟩, ⟨13, true, (311003/1000000)⟩, ⟨249, true, (709631/1000000)⟩, ⟨124, true, (709631/1000000)⟩, ⟨35, true, (712263/1000000)⟩, ⟨289, true, (88339/200000)⟩, ⟨367, true, (140457/1000000)⟩, ⟨478, true, (116627/1000000)⟩, ⟨468, true, (29371/200000)⟩, ⟨17, true, (210357/1000000)⟩, ⟨16, true, (125003/1000000)⟩, ⟨467, true, (109781/1000000)⟩, ⟨146, true, (402797/1000000)⟩, ⟨29, true, (15233/125000)⟩, ⟨279, true, (341029/1000000)⟩, ⟨235, true, (360513/1000000)⟩, ⟨38, true, (43183/125000)⟩, ⟨28, true, (303297/1000000)⟩, ⟨89, true, (11299/40000)⟩, ⟨158, false, (164372971247/250000000000)⟩, ⟨489, false, (97427609931/200000000000)⟩, ⟨134, false, (13149103953/15625000000)⟩, ⟨128, false, (9129332585201/11000000000000)⟩, ⟨259, false, (139671/200000)⟩, ⟨249, false, (873249/1000000)⟩, ⟨124, false, (861566765497/1000000000000)⟩, ⟨245, false, (328983325929/500000000000)⟩, ⟨58, false, (390288282333/500000000000)⟩, ⟨14, false, (366859/500000)⟩, ⟨45, false, (2558492253/3906250000)⟩, ⟨38, false, (2990626471309/5500000000000)⟩, ⟨35, false, (412553/500000)⟩, ⟨34, false, (374817083537/500000000000)⟩, ⟨28, false, (5326035051149/11000000000000)⟩, ⟨25, false, (626640125521/1000000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (155339775757/1000000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (541610239047/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (67179100833/125000000000)⟩, ⟨345, true, (87447/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 25, 29, 30, 31, 32, 33, 39, 40, 44, 45, 49, 53, 55, 56, 57, 58, 59, 61, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.polynomial 22, [71, 39, 35, 75, 70, 0, 54], ⟨679, true, (78143/500000)⟩⟩, ⟨.polynomial 24, [79, 21, 76, 37, 38, 75, 56], ⟨368, true, (160039/1000000)⟩⟩, ⟨.polynomial 87, [65, 72, 35, 21, 18, 7, 47], ⟨156, true, (63521/250000)⟩⟩, ⟨.polynomial 81, [41, 6, 29, 24, 37, 18, 49], ⟨89, true, (28413/100000)⟩⟩, ⟨.polynomial 26, [29, 32, 15, 81, 41, 66, 52], ⟨347, true, (16771/100000)⟩⟩, ⟨.polynomial 82, [72, 36, 15, 69, 42, 38, 58], ⟨168, true, (225361/1000000)⟩⟩, ⟨.polynomial 88, [85, 19, 80], ⟨25, true, (384287/1000000)⟩⟩, ⟨.polynomial 30, [86, 82, 9], ⟨28, true, (303591/1000000)⟩⟩]
def state52 : List Endpoint := [⟨28, true, (303591/1000000)⟩, ⟨25, true, (384287/1000000)⟩, ⟨168, true, (225361/1000000)⟩, ⟨347, true, (16771/100000)⟩, ⟨89, true, (28413/100000)⟩, ⟨156, true, (63521/250000)⟩, ⟨368, true, (160039/1000000)⟩, ⟨679, true, (78143/500000)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 33, [86, 83, 6], ⟨38, true, (346039/1000000)⟩⟩, ⟨.polynomial 72, [15, 9, 66], ⟨58, true, (447911/1000000)⟩⟩, ⟨.polynomial 35, [14, 83, 75], ⟨235, true, (361313/1000000)⟩⟩, ⟨.polynomial 36, [19, 84, 73], ⟨245, true, (42279/125000)⟩⟩, ⟨.polynomial 84, [58, 20, 72], ⟨127, false, (123267/200000)⟩⟩, ⟨.polynomial 39, [85, 15, 7], ⟨128, true, (27247/62500)⟩⟩, ⟨.polynomial 40, [85, 84, 13], ⟨279, true, (171143/500000)⟩⟩, ⟨.polynomial 85, [47, 22, 14], ⟨469, true, (1809/5000)⟩⟩]
def state53 : List Endpoint := [⟨469, true, (1809/5000)⟩, ⟨279, true, (171143/500000)⟩, ⟨128, true, (27247/62500)⟩, ⟨127, false, (123267/200000)⟩, ⟨245, true, (42279/125000)⟩, ⟨235, true, (361313/1000000)⟩, ⟨58, true, (447911/1000000)⟩, ⟨38, true, (346039/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 89, [9, 60], ⟨29, true, (121951/1000000)⟩⟩, ⟨.polynomial 46, [6, 64], ⟨234, true, (5157/40000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [72, 20, 93, 97, 39, 42, 33], ⟨146, true, (201783/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [73, 21, 94, 98, 49, 37, 75], ⟨167, true, (34443/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [71, 18, 95, 98, 45, 10], ⟨56, true, (198429/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [72, 19, 96, 99, 73, 32], ⟨356, false, (102793/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [73, 20, 97, 100, 99, 17, 50], ⟨467, true, (109819/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [73, 85, 29, 100, 98, 52, 37], ⟨678, true, (2791/20000)⟩⟩]
def state54 : List Endpoint := [⟨678, true, (2791/20000)⟩, ⟨467, true, (109819/1000000)⟩, ⟨356, false, (102793/200000)⟩, ⟨56, true, (198429/1000000)⟩, ⟨167, true, (34443/200000)⟩, ⟨146, true, (201783/500000)⟩, ⟨234, true, (5157/40000)⟩, ⟨29, true, (121951/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 2,8, false⟩, [73, 84, 54, 101, 16, 33, 10], ⟨278, true, (186813/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [71, 6, 97, 37, 44, 86, 84], ⟨569, true, (51/200)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [72, 86, 44, 34, 49, 29], ⟨479, true, (11967/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [72, 11, 97, 39, 107, 48, 103], ⟨16, true, (125307/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [73, 1, 13, 36, 108, 49, 104], ⟨17, true, (105953/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [73, 3, 99, 103, 17, 52], ⟨246, true, (17443/125000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,1, true⟩, [74, 4, 100, 104, 76, 93, 33], ⟨146, false, (149247/250000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [18, 11, 102, 103, 13, 99, 26], ⟨346, true, (196417/1000000)⟩⟩]
def state55 : List Endpoint := [⟨346, true, (196417/1000000)⟩, ⟨146, false, (149247/250000)⟩, ⟨246, true, (17443/125000)⟩, ⟨17, true, (105953/500000)⟩, ⟨16, true, (125307/1000000)⟩, ⟨479, true, (11967/125000)⟩, ⟨569, true, (51/200)⟩, ⟨278, true, (186813/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨346, true, (196417/1000000)⟩, ⟨146, false, (149247/250000)⟩, ⟨246, true, (17443/125000)⟩, ⟨17, true, (105953/500000)⟩, ⟨16, true, (125307/1000000)⟩, ⟨569, true, (51/200)⟩, ⟨278, true, (186813/1000000)⟩, ⟨678, true, (2791/20000)⟩, ⟨467, true, (109819/1000000)⟩, ⟨356, false, (102793/200000)⟩, ⟨56, true, (198429/1000000)⟩, ⟨167, true, (34443/200000)⟩, ⟨146, true, (201783/500000)⟩, ⟨234, true, (5157/40000)⟩, ⟨29, true, (121951/1000000)⟩, ⟨279, true, (171143/500000)⟩, ⟨127, false, (123267/200000)⟩, ⟨235, true, (361313/1000000)⟩, ⟨38, true, (346039/1000000)⟩, ⟨28, true, (303591/1000000)⟩, ⟨89, true, (28413/100000)⟩, ⟨156, true, (63521/250000)⟩, ⟨368, true, (160039/1000000)⟩, ⟨78, true, (190169/1000000)⟩, ⟨46, true, (132209/1000000)⟩, ⟨149, true, (108307/1000000)⟩, ⟨248, true, (62341/500000)⟩, ⟨148, true, (302627/1000000)⟩, ⟨356, true, (326457/1000000)⟩, ⟨13, true, (311003/1000000)⟩, ⟨249, true, (709631/1000000)⟩, ⟨124, true, (709631/1000000)⟩, ⟨35, true, (712263/1000000)⟩, ⟨367, true, (140457/1000000)⟩, ⟨478, true, (116627/1000000)⟩, ⟨158, false, (164372971247/250000000000)⟩, ⟨489, false, (97427609931/200000000000)⟩, ⟨134, false, (13149103953/15625000000)⟩, ⟨128, false, (9129332585201/11000000000000)⟩, ⟨259, false, (139671/200000)⟩, ⟨249, false, (873249/1000000)⟩, ⟨124, false, (861566765497/1000000000000)⟩, ⟨245, false, (328983325929/500000000000)⟩, ⟨58, false, (390288282333/500000000000)⟩, ⟨14, false, (366859/500000)⟩, ⟨45, false, (2558492253/3906250000)⟩, ⟨38, false, (2990626471309/5500000000000)⟩, ⟨35, false, (412553/500000)⟩, ⟨34, false, (374817083537/500000000000)⟩, ⟨28, false, (5326035051149/11000000000000)⟩, ⟨25, false, (626640125521/1000000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (155339775757/1000000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (541610239047/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (67179100833/125000000000)⟩, ⟨345, true, (87447/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 21, 23, 24, 28, 29, 30, 32, 33, 35, 41, 47, 49, 54, 55, 56, 57, 59, 60, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 4,8, true⟩, [16, 11, 66, 67, 26, 27, 34], ⟨468, true, (146943/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [10, 54, 34, 61, 33, 11], ⟨57, true, (82393/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [11, 55, 35, 62, 63, 23], ⟨157, true, (143977/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [4, 14, 11, 58, 34, 5], ⟨247, true, (76139/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [39, 55, 56, 1, 36, 33, 22], ⟨37, true, (46929/125000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [40, 56, 57, 2, 15, 9, 75], ⟨67, true, (56241/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [41, 57, 58, 3, 34, 65, 28], ⟨367, true, (140701/1000000)⟩⟩, ⟨.polynomial 74, [37, 43], ⟨289, true, (220879/500000)⟩⟩]
def state56 : List Endpoint := [⟨289, true, (220879/500000)⟩, ⟨367, true, (140701/1000000)⟩, ⟨67, true, (56241/500000)⟩, ⟨37, true, (46929/125000)⟩, ⟨247, true, (76139/500000)⟩, ⟨157, true, (143977/1000000)⟩, ⟨57, true, (82393/500000)⟩, ⟨468, true, (146943/1000000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 48, [2, 61], ⟨35, true, (178083/250000)⟩⟩, ⟨.polynomial 49, [75, 17], ⟨124, true, (709669/1000000)⟩⟩, ⟨.polynomial 50, [76, 18], ⟨249, true, (709669/1000000)⟩⟩, ⟨.polynomial 52, [85, 5, 77], ⟨27, true, (149241/500000)⟩⟩, ⟨.polynomial 53, [85, 36, 12], ⟨34, true, (210813/500000)⟩⟩, ⟨.polynomial 75, [60, 8, 73], ⟨57, false, (178337/500000)⟩⟩, ⟨.polynomial 54, [87, 18, 73], ⟨13, true, (311307/1000000)⟩⟩, ⟨.polynomial 56, [87, 18, 70], ⟨14, true, (198953/500000)⟩⟩]
def state57 : List Endpoint := [⟨14, true, (198953/500000)⟩, ⟨13, true, (311307/1000000)⟩, ⟨57, false, (178337/500000)⟩, ⟨34, true, (210813/500000)⟩, ⟨27, true, (149241/500000)⟩, ⟨249, true, (709669/1000000)⟩, ⟨124, true, (709669/1000000)⟩, ⟨35, true, (178083/250000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 76, [14, 39, 68], ⟨58, true, (89591/200000)⟩⟩, ⟨.polynomial 58, [13, 85, 74], ⟨245, true, (169139/500000)⟩⟩, ⟨.polynomial 59, [86, 24, 70], ⟨258, true, (372813/1000000)⟩⟩, ⟨.polynomial 60, [88, 84, 24], ⟨259, true, (441/1000)⟩⟩, ⟨.polynomial 61, [87, 86, 31], ⟨127, true, (71643/200000)⟩⟩, ⟨.polynomial 62, [81, 14, 74], ⟨356, true, (326701/1000000)⟩⟩, ⟨.polynomial 86, [79, 30, 75], ⟨456, true, (295819/1000000)⟩⟩, ⟨.polynomial 65, [76, 75, 30], ⟨568, true, (6511/20000)⟩⟩]
def state58 : List Endpoint := [⟨568, true, (6511/20000)⟩, ⟨456, true, (295819/1000000)⟩, ⟨356, true, (326701/1000000)⟩, ⟨127, true, (71643/200000)⟩, ⟨259, true, (441/1000)⟩, ⟨258, true, (372813/1000000)⟩, ⟨245, true, (169139/500000)⟩, ⟨58, true, (89591/200000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 1, [15, 94, 97, 7, 70], ⟨56, true, (12403/62500)⟩⟩, ⟨.polynomial 2, [7, 90, 14, 94, 64], ⟨246, true, (27911/200000)⟩⟩, ⟨.polynomial 3, [17, 88, 44, 90, 74], ⟨358, true, (33821/200000)⟩⟩, ⟨.polynomial 68, [12, 0, 45, 88, 74], ⟨138, true, (145473/500000)⟩⟩, ⟨.polynomial 6, [15, 55, 12, 90, 65], ⟨48, true, (195593/1000000)⟩⟩, ⟨.polynomial 7, [42, 56, 19, 91, 66], ⟨248, true, (124789/1000000)⟩⟩, ⟨.polynomial 69, [20, 38, 4, 85, 31], ⟨247, true, (152287/1000000)⟩⟩, ⟨.polynomial 78, [0, 56, 20, 86, 72], ⟨479, true, (95747/1000000)⟩⟩]
def state59 : List Endpoint := [⟨479, true, (95747/1000000)⟩, ⟨247, true, (152287/1000000)⟩, ⟨248, true, (124789/1000000)⟩, ⟨48, true, (195593/1000000)⟩, ⟨138, true, (145473/500000)⟩, ⟨358, true, (33821/200000)⟩, ⟨246, true, (27911/200000)⟩, ⟨56, true, (12403/62500)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 8, [23, 85, 7, 92, 41], ⟨57, true, (82401/500000)⟩⟩, ⟨.polynomial 10, [108, 58, 104, 23, 77], ⟨129, true, (103679/1000000)⟩⟩, ⟨.polynomial 79, [22, 94, 29, 102, 20], ⟨237, true, (175717/1000000)⟩⟩, ⟨.polynomial 13, [24, 89, 1, 91, 74], ⟨149, true, (108313/1000000)⟩⟩, ⟨.polynomial 14, [105, 54, 12, 112, 17, 109, 83], ⟨268, true, (117717/1000000)⟩⟩, ⟨.polynomial 70, [27, 107, 64, 111, 7, 41, 75], ⟨46, true, (5291/40000)⟩⟩, ⟨.polynomial 71, [65, 33, 10, 110, 100, 41, 75], ⟨78, true, (190579/1000000)⟩⟩, ⟨.polynomial 22, [105, 59, 54, 109, 104, 0, 88], ⟨679, true, (39231/250000)⟩⟩]
def state60 : List Endpoint := [⟨679, true, (39231/250000)⟩, ⟨78, true, (190579/1000000)⟩, ⟨46, true, (5291/40000)⟩, ⟨268, true, (117717/1000000)⟩, ⟨149, true, (108313/1000000)⟩, ⟨237, true, (175717/1000000)⟩, ⟨129, true, (103679/1000000)⟩, ⟨57, true, (82401/500000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def kept61 : List Endpoint := [⟨679, true, (39231/250000)⟩, ⟨78, true, (190579/1000000)⟩, ⟨46, true, (5291/40000)⟩, ⟨268, true, (117717/1000000)⟩, ⟨149, true, (108313/1000000)⟩, ⟨237, true, (175717/1000000)⟩, ⟨129, true, (103679/1000000)⟩, ⟨57, true, (82401/500000)⟩, ⟨479, true, (95747/1000000)⟩, ⟨247, true, (152287/1000000)⟩, ⟨248, true, (124789/1000000)⟩, ⟨48, true, (195593/1000000)⟩, ⟨358, true, (33821/200000)⟩, ⟨246, true, (27911/200000)⟩, ⟨56, true, (12403/62500)⟩, ⟨568, true, (6511/20000)⟩, ⟨456, true, (295819/1000000)⟩, ⟨356, true, (326701/1000000)⟩, ⟨127, true, (71643/200000)⟩, ⟨259, true, (441/1000)⟩, ⟨258, true, (372813/1000000)⟩, ⟨14, true, (198953/500000)⟩, ⟨13, true, (311307/1000000)⟩, ⟨249, true, (709669/1000000)⟩, ⟨124, true, (709669/1000000)⟩, ⟨35, true, (178083/250000)⟩, ⟨289, true, (220879/500000)⟩, ⟨367, true, (140701/1000000)⟩, ⟨468, true, (146943/1000000)⟩, ⟨17, true, (105953/500000)⟩, ⟨16, true, (125307/1000000)⟩, ⟨467, true, (109819/1000000)⟩, ⟨146, true, (201783/500000)⟩, ⟨29, true, (121951/1000000)⟩, ⟨235, true, (361313/1000000)⟩, ⟨38, true, (346039/1000000)⟩, ⟨28, true, (303591/1000000)⟩, ⟨148, true, (302627/1000000)⟩, ⟨478, true, (116627/1000000)⟩, ⟨158, false, (164372971247/250000000000)⟩, ⟨489, false, (97427609931/200000000000)⟩, ⟨134, false, (13149103953/15625000000)⟩, ⟨128, false, (9129332585201/11000000000000)⟩, ⟨259, false, (139671/200000)⟩, ⟨249, false, (873249/1000000)⟩, ⟨124, false, (861566765497/1000000000000)⟩, ⟨245, false, (328983325929/500000000000)⟩, ⟨58, false, (390288282333/500000000000)⟩, ⟨14, false, (366859/500000)⟩, ⟨45, false, (2558492253/3906250000)⟩, ⟨38, false, (2990626471309/5500000000000)⟩, ⟨35, false, (412553/500000)⟩, ⟨34, false, (374817083537/500000000000)⟩, ⟨28, false, (5326035051149/11000000000000)⟩, ⟨25, false, (626640125521/1000000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (155339775757/1000000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (541610239047/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (67179100833/125000000000)⟩, ⟨345, true, (87447/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked61 : references state60 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 25, 29, 30, 31, 32, 33, 39, 43, 44, 48, 52, 54, 57, 58, 59, 67, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept61 := by decide +kernel

def steps61 : List Step := [⟨.polynomial 24, [77, 20, 74, 34, 35, 73, 54], ⟨368, true, (160307/1000000)⟩⟩, ⟨.polynomial 87, [63, 70, 33, 20, 17, 7, 45], ⟨156, true, (25547/100000)⟩⟩, ⟨.polynomial 81, [38, 6, 28, 23, 35, 39, 47], ⟨89, true, (285023/1000000)⟩⟩, ⟨.polynomial 26, [28, 41, 15, 79, 38, 64, 50], ⟨347, true, (83903/500000)⟩⟩, ⟨.polynomial 82, [70, 34, 15, 67, 39, 36, 56], ⟨168, true, (226101/1000000)⟩⟩, ⟨.polynomial 88, [83, 19, 78], ⟨25, true, (6007/15625)⟩⟩, ⟨.polynomial 30, [84, 80, 9], ⟨28, true, (303717/1000000)⟩⟩, ⟨.polynomial 33, [84, 81, 6], ⟨38, true, (346307/1000000)⟩⟩]
def state61 : List Endpoint := [⟨38, true, (346307/1000000)⟩, ⟨28, true, (303717/1000000)⟩, ⟨25, true, (6007/15625)⟩, ⟨168, true, (226101/1000000)⟩, ⟨347, true, (83903/500000)⟩, ⟨89, true, (285023/1000000)⟩, ⟨156, true, (25547/100000)⟩, ⟨368, true, (160307/1000000)⟩] ++ kept61
theorem checked61 : replayWithCorners facts clauses kept61 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 72, [15, 9, 64], ⟨58, true, (448381/1000000)⟩⟩, ⟨.polynomial 35, [14, 81, 73], ⟨235, true, (361717/1000000)⟩⟩, ⟨.polynomial 36, [19, 82, 71], ⟨245, true, (338287/1000000)⟩⟩, ⟨.polynomial 84, [56, 20, 70], ⟨127, false, (15407/25000)⟩⟩, ⟨.polynomial 39, [83, 15, 7], ⟨128, true, (218409/500000)⟩⟩, ⟨.polynomial 40, [83, 82, 13], ⟨279, true, (85731/250000)⟩⟩, ⟨.polynomial 85, [45, 22, 14], ⟨469, true, (36249/100000)⟩⟩, ⟨.polynomial 89, [9, 58], ⟨29, true, (122003/1000000)⟩⟩]
def state62 : List Endpoint := [⟨29, true, (122003/1000000)⟩, ⟨469, true, (36249/100000)⟩, ⟨279, true, (85731/250000)⟩, ⟨128, true, (218409/500000)⟩, ⟨127, false, (15407/25000)⟩, ⟨245, true, (338287/1000000)⟩, ⟨235, true, (361717/1000000)⟩, ⟨58, true, (448381/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 46, [6, 62], ⟨234, true, (12907/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [70, 20, 91, 95, 38, 41, 54], ⟨146, true, (201987/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [71, 21, 92, 96, 47, 36, 73], ⟨167, true, (3457/20000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [69, 18, 93, 96, 44, 10], ⟨56, true, (198521/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [70, 19, 94, 97, 71, 32], ⟨356, false, (513941/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [71, 20, 95, 98, 97, 17, 59], ⟨467, true, (21967/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [71, 83, 29, 98, 96, 50, 37], ⟨678, true, (17449/125000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,8, false⟩, [71, 82, 52, 99, 16, 33, 10], ⟨278, true, (93509/500000)⟩⟩]
def state63 : List Endpoint := [⟨278, true, (93509/500000)⟩, ⟨678, true, (17449/125000)⟩, ⟨467, true, (21967/200000)⟩, ⟨356, false, (513941/1000000)⟩, ⟨56, true, (198521/1000000)⟩, ⟨167, true, (3457/20000)⟩, ⟨146, true, (201987/500000)⟩, ⟨234, true, (12907/100000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [69, 6, 95, 37, 43, 84, 82], ⟨569, true, (256171/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [70, 84, 43, 34, 48, 29], ⟨479, true, (23937/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [70, 11, 95, 39, 105, 47, 101], ⟨16, true, (3921/31250)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [71, 1, 13, 36, 106, 48, 102], ⟨17, true, (3324/15625)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [71, 3, 97, 101, 17, 51], ⟨246, true, (34889/250000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,1, true⟩, [72, 4, 98, 102, 74, 91, 33], ⟨146, false, (596987/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [18, 11, 100, 101, 13, 97, 26], ⟨346, true, (196539/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,8, true⟩, [19, 12, 101, 102, 41, 68, 69], ⟨468, true, (18373/125000)⟩⟩]
def state64 : List Endpoint := [⟨468, true, (18373/125000)⟩, ⟨346, true, (196539/1000000)⟩, ⟨146, false, (596987/1000000)⟩, ⟨246, true, (34889/250000)⟩, ⟨17, true, (3324/15625)⟩, ⟨16, true, (3921/31250)⟩, ⟨479, true, (23937/250000)⟩, ⟨569, true, (256171/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def kept65 : List Endpoint := [⟨468, true, (18373/125000)⟩, ⟨346, true, (196539/1000000)⟩, ⟨146, false, (596987/1000000)⟩, ⟨246, true, (34889/250000)⟩, ⟨17, true, (3324/15625)⟩, ⟨16, true, (3921/31250)⟩, ⟨569, true, (256171/1000000)⟩, ⟨278, true, (93509/500000)⟩, ⟨678, true, (17449/125000)⟩, ⟨467, true, (21967/200000)⟩, ⟨356, false, (513941/1000000)⟩, ⟨56, true, (198521/1000000)⟩, ⟨167, true, (3457/20000)⟩, ⟨146, true, (201987/500000)⟩, ⟨234, true, (12907/100000)⟩, ⟨29, true, (122003/1000000)⟩, ⟨279, true, (85731/250000)⟩, ⟨235, true, (361717/1000000)⟩, ⟨38, true, (346307/1000000)⟩, ⟨28, true, (303717/1000000)⟩, ⟨89, true, (285023/1000000)⟩, ⟨156, true, (25547/100000)⟩, ⟨368, true, (160307/1000000)⟩, ⟨78, true, (190579/1000000)⟩, ⟨46, true, (5291/40000)⟩, ⟨149, true, (108313/1000000)⟩, ⟨356, true, (326701/1000000)⟩, ⟨13, true, (311307/1000000)⟩, ⟨249, true, (709669/1000000)⟩, ⟨124, true, (709669/1000000)⟩, ⟨35, true, (178083/250000)⟩, ⟨367, true, (140701/1000000)⟩, ⟨148, true, (302627/1000000)⟩, ⟨478, true, (116627/1000000)⟩, ⟨158, false, (164372971247/250000000000)⟩, ⟨489, false, (97427609931/200000000000)⟩, ⟨134, false, (13149103953/15625000000)⟩, ⟨128, false, (9129332585201/11000000000000)⟩, ⟨259, false, (139671/200000)⟩, ⟨249, false, (873249/1000000)⟩, ⟨124, false, (861566765497/1000000000000)⟩, ⟨245, false, (328983325929/500000000000)⟩, ⟨58, false, (390288282333/500000000000)⟩, ⟨14, false, (366859/500000)⟩, ⟨45, false, (2558492253/3906250000)⟩, ⟨38, false, (2990626471309/5500000000000)⟩, ⟨35, false, (412553/500000)⟩, ⟨34, false, (374817083537/500000000000)⟩, ⟨28, false, (5326035051149/11000000000000)⟩, ⟨25, false, (626640125521/1000000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (155339775757/1000000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (541610239047/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (67179100833/125000000000)⟩, ⟨345, true, (87447/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked65 : references state64 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 22, 24, 25, 29, 30, 31, 33, 34, 36, 49, 54, 55, 56, 57, 59, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept65 := by decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [10, 52, 31, 59, 30, 11], ⟨57, true, (164823/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [11, 53, 32, 60, 61, 22], ⟨157, true, (28847/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [4, 14, 11, 56, 31, 5], ⟨247, true, (76153/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [37, 53, 54, 1, 33, 30, 21], ⟨37, true, (93927/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [38, 54, 55, 2, 15, 9, 73], ⟨67, true, (56259/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [39, 55, 56, 3, 31, 63, 27], ⟨367, true, (140821/1000000)⟩⟩, ⟨.polynomial 74, [34, 41], ⟨289, true, (220891/500000)⟩⟩, ⟨.polynomial 48, [2, 59], ⟨35, true, (44523/62500)⟩⟩]
def state65 : List Endpoint := [⟨35, true, (44523/62500)⟩, ⟨289, true, (220891/500000)⟩, ⟨367, true, (140821/1000000)⟩, ⟨67, true, (56259/500000)⟩, ⟨37, true, (93927/250000)⟩, ⟨247, true, (76153/500000)⟩, ⟨157, true, (28847/200000)⟩, ⟨57, true, (164823/1000000)⟩] ++ kept65
theorem checked65 : replayWithCorners facts clauses kept65 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 49, [73, 17], ⟨124, true, (141937/200000)⟩⟩, ⟨.polynomial 50, [74, 18], ⟨249, true, (141937/200000)⟩⟩, ⟨.polynomial 52, [83, 5, 75], ⟨27, true, (149259/500000)⟩⟩, ⟨.polynomial 53, [83, 35, 12], ⟨34, true, (210907/500000)⟩⟩, ⟨.polynomial 75, [58, 8, 71], ⟨57, false, (178199/500000)⟩⟩, ⟨.polynomial 54, [85, 18, 71], ⟨13, true, (19467/62500)⟩⟩, ⟨.polynomial 56, [85, 18, 68], ⟨14, true, (24921/62500)⟩⟩, ⟨.polynomial 76, [14, 38, 66], ⟨58, true, (224201/500000)⟩⟩]
def state66 : List Endpoint := [⟨58, true, (224201/500000)⟩, ⟨14, true, (24921/62500)⟩, ⟨13, true, (19467/62500)⟩, ⟨57, false, (178199/500000)⟩, ⟨34, true, (210907/500000)⟩, ⟨27, true, (149259/500000)⟩, ⟨249, true, (141937/200000)⟩, ⟨124, true, (141937/200000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 58, [13, 83, 72], ⟨245, true, (169153/500000)⟩⟩, ⟨.polynomial 59, [84, 24, 68], ⟨258, true, (186509/500000)⟩⟩, ⟨.polynomial 60, [86, 82, 24], ⟨259, true, (442171/1000000)⟩⟩, ⟨.polynomial 61, [85, 84, 31], ⟨127, true, (7177/20000)⟩⟩, ⟨.polynomial 62, [79, 14, 72], ⟨356, true, (326821/1000000)⟩⟩, ⟨.polynomial 86, [77, 30, 73], ⟨456, true, (59167/200000)⟩⟩, ⟨.polynomial 65, [74, 73, 30], ⟨568, true, (40699/125000)⟩⟩, ⟨.polynomial 1, [15, 92, 95, 7, 68], ⟨56, true, (198531/1000000)⟩⟩]
def state67 : List Endpoint := [⟨56, true, (198531/1000000)⟩, ⟨568, true, (40699/125000)⟩, ⟨456, true, (59167/200000)⟩, ⟨356, true, (326821/1000000)⟩, ⟨127, true, (7177/20000)⟩, ⟨259, true, (442171/1000000)⟩, ⟨258, true, (186509/500000)⟩, ⟨245, true, (169153/500000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 2, [7, 88, 14, 92, 62], ⟨246, true, (139561/1000000)⟩⟩, ⟨.polynomial 3, [17, 86, 43, 88, 72], ⟨358, true, (42293/250000)⟩⟩, ⟨.polynomial 68, [12, 0, 44, 86, 72], ⟨138, true, (291181/1000000)⟩⟩, ⟨.polynomial 6, [15, 59, 12, 88, 63], ⟨48, true, (195753/1000000)⟩⟩, ⟨.polynomial 7, [42, 60, 19, 89, 64], ⟨248, true, (124843/1000000)⟩⟩, ⟨.polynomial 69, [20, 38, 4, 83, 31], ⟨247, true, (15231/100000)⟩⟩, ⟨.polynomial 78, [0, 55, 20, 84, 70], ⟨479, true, (95753/1000000)⟩⟩, ⟨.polynomial 8, [23, 83, 7, 90, 41], ⟨57, true, (164831/1000000)⟩⟩]
def state68 : List Endpoint := [⟨57, true, (164831/1000000)⟩, ⟨479, true, (95753/1000000)⟩, ⟨247, true, (15231/100000)⟩, ⟨248, true, (124843/1000000)⟩, ⟨48, true, (195753/1000000)⟩, ⟨138, true, (291181/1000000)⟩, ⟨358, true, (42293/250000)⟩, ⟨246, true, (139561/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 10, [106, 57, 102, 23, 75], ⟨129, true, (51841/500000)⟩⟩, ⟨.polynomial 79, [22, 92, 29, 100, 20], ⟨237, true, (35187/200000)⟩⟩, ⟨.polynomial 13, [24, 87, 1, 89, 72], ⟨149, true, (27079/250000)⟩⟩, ⟨.polynomial 14, [103, 53, 12, 110, 17, 107, 81], ⟨268, true, (4711/40000)⟩⟩, ⟨.polynomial 70, [27, 105, 68, 109, 7, 41, 73], ⟨46, true, (13231/100000)⟩⟩, ⟨.polynomial 71, [69, 33, 10, 108, 98, 41, 73], ⟨78, true, (47699/250000)⟩⟩, ⟨.polynomial 22, [103, 58, 54, 107, 102, 0, 86], ⟨679, true, (7863/50000)⟩⟩, ⟨.polynomial 24, [111, 21, 108, 56, 57, 107, 88], ⟨368, true, (80219/500000)⟩⟩]
def state69 : List Endpoint := [⟨368, true, (80219/500000)⟩, ⟨679, true, (7863/50000)⟩, ⟨78, true, (47699/250000)⟩, ⟨46, true, (13231/100000)⟩, ⟨268, true, (4711/40000)⟩, ⟨149, true, (27079/250000)⟩, ⟨237, true, (35187/200000)⟩, ⟨129, true, (51841/500000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def kept70 : List Endpoint := [⟨368, true, (80219/500000)⟩, ⟨679, true, (7863/50000)⟩, ⟨78, true, (47699/250000)⟩, ⟨46, true, (13231/100000)⟩, ⟨268, true, (4711/40000)⟩, ⟨149, true, (27079/250000)⟩, ⟨237, true, (35187/200000)⟩, ⟨129, true, (51841/500000)⟩, ⟨57, true, (164831/1000000)⟩, ⟨479, true, (95753/1000000)⟩, ⟨247, true, (15231/100000)⟩, ⟨248, true, (124843/1000000)⟩, ⟨48, true, (195753/1000000)⟩, ⟨358, true, (42293/250000)⟩, ⟨246, true, (139561/1000000)⟩, ⟨56, true, (198531/1000000)⟩, ⟨568, true, (40699/125000)⟩, ⟨456, true, (59167/200000)⟩, ⟨356, true, (326821/1000000)⟩, ⟨127, true, (7177/20000)⟩, ⟨259, true, (442171/1000000)⟩, ⟨14, true, (24921/62500)⟩, ⟨13, true, (19467/62500)⟩, ⟨249, true, (141937/200000)⟩, ⟨124, true, (141937/200000)⟩, ⟨35, true, (44523/62500)⟩, ⟨289, true, (220891/500000)⟩, ⟨367, true, (140821/1000000)⟩, ⟨468, true, (18373/125000)⟩, ⟨17, true, (3324/15625)⟩, ⟨16, true, (3921/31250)⟩, ⟨467, true, (21967/200000)⟩, ⟨146, true, (201987/500000)⟩, ⟨29, true, (122003/1000000)⟩, ⟨38, true, (346307/1000000)⟩, ⟨28, true, (303717/1000000)⟩, ⟨148, true, (302627/1000000)⟩, ⟨478, true, (116627/1000000)⟩, ⟨158, false, (164372971247/250000000000)⟩, ⟨489, false, (97427609931/200000000000)⟩, ⟨134, false, (13149103953/15625000000)⟩, ⟨259, false, (139671/200000)⟩, ⟨249, false, (873249/1000000)⟩, ⟨124, false, (861566765497/1000000000000)⟩, ⟨245, false, (328983325929/500000000000)⟩, ⟨58, false, (390288282333/500000000000)⟩, ⟨14, false, (366859/500000)⟩, ⟨45, false, (2558492253/3906250000)⟩, ⟨38, false, (2990626471309/5500000000000)⟩, ⟨35, false, (412553/500000)⟩, ⟨34, false, (374817083537/500000000000)⟩, ⟨28, false, (5326035051149/11000000000000)⟩, ⟨25, false, (626640125521/1000000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (155339775757/1000000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (541610239047/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (67179100833/125000000000)⟩, ⟨345, true, (87447/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked70 : references state69 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 25, 26, 30, 31, 32, 33, 34, 40, 44, 45, 49, 53, 55, 58, 59, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept70 := by decide +kernel

def steps70 : List Step := [⟨.polynomial 87, [60, 67, 32, 20, 17, 7, 42], ⟨156, true, (256221/1000000)⟩⟩, ⟨.polynomial 81, [36, 6, 27, 22, 34, 37, 44], ⟨89, true, (57099/200000)⟩⟩, ⟨.polynomial 26, [27, 39, 15, 76, 36, 61, 47], ⟨347, true, (167851/1000000)⟩⟩, ⟨.polynomial 82, [67, 33, 15, 64, 37, 35, 53], ⟨168, true, (113237/500000)⟩⟩, ⟨.polynomial 88, [80, 19, 75], ⟨25, true, (384531/1000000)⟩⟩, ⟨.polynomial 30, [81, 77, 9], ⟨28, true, (12151/40000)⟩⟩, ⟨.polynomial 33, [81, 78, 6], ⟨38, true, (173219/500000)⟩⟩, ⟨.polynomial 72, [15, 9, 61], ⟨58, true, (448627/1000000)⟩⟩]
def state70 : List Endpoint := [⟨58, true, (448627/1000000)⟩, ⟨38, true, (173219/500000)⟩, ⟨28, true, (12151/40000)⟩, ⟨25, true, (384531/1000000)⟩, ⟨168, true, (113237/500000)⟩, ⟨347, true, (167851/1000000)⟩, ⟨89, true, (57099/200000)⟩, ⟨156, true, (256221/1000000)⟩] ++ kept70
theorem checked70 : replayWithCorners facts clauses kept70 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 35, [14, 78, 70], ⟨235, true, (72387/200000)⟩⟩, ⟨.polynomial 84, [52, 19, 66], ⟨127, false, (616257/1000000)⟩⟩, ⟨.polynomial 39, [79, 14, 6], ⟨128, true, (437249/1000000)⟩⟩, ⟨.polynomial 40, [79, 78, 12], ⟨279, true, (17163/50000)⟩⟩, ⟨.polynomial 85, [43, 21, 13], ⟨469, true, (11339/31250)⟩⟩, ⟨.polynomial 89, [8, 54], ⟨29, true, (122029/1000000)⟩⟩, ⟨.polynomial 46, [5, 58], ⟨234, true, (129147/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [66, 19, 87, 91, 36, 39, 51], ⟨146, true, (40419/100000)⟩⟩]
def state71 : List Endpoint := [⟨146, true, (40419/100000)⟩, ⟨234, true, (129147/1000000)⟩, ⟨29, true, (122029/1000000)⟩, ⟨469, true, (11339/31250)⟩, ⟨279, true, (17163/50000)⟩, ⟨128, true, (437249/1000000)⟩, ⟨127, false, (616257/1000000)⟩, ⟨235, true, (72387/200000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [67, 20, 88, 92, 45, 35, 69], ⟨167, true, (43297/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [65, 17, 89, 92, 42, 9], ⟨56, true, (19857/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [66, 18, 90, 93, 67, 31], ⟨356, false, (513929/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [67, 19, 91, 94, 93, 16, 56], ⟨467, true, (109843/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [67, 79, 28, 94, 92, 48, 36], ⟨678, true, (139611/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,8, false⟩, [67, 78, 50, 95, 15, 32, 10], ⟨278, true, (2339/12500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [65, 6, 91, 36, 42, 80, 78], ⟨569, true, (256807/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [65, 10, 90, 37, 100, 44, 96], ⟨16, true, (3139/25000)⟩⟩]
def state72 : List Endpoint := [⟨16, true, (3139/25000)⟩, ⟨569, true, (256807/1000000)⟩, ⟨278, true, (2339/12500)⟩, ⟨678, true, (139611/1000000)⟩, ⟨467, true, (109843/1000000)⟩, ⟨356, false, (513929/1000000)⟩, ⟨56, true, (19857/100000)⟩, ⟨167, true, (43297/250000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [66, 33, 12, 34, 101, 45, 97], ⟨17, true, (213179/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,1, true⟩, [66, 2, 92, 96, 68, 85, 30], ⟨146, false, (298493/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [16, 9, 94, 95, 11, 91, 23], ⟨346, true, (98301/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [8, 82, 54, 89, 52, 9], ⟨57, true, (82421/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [9, 83, 55, 90, 91, 27], ⟨157, true, (72187/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [3, 12, 9, 86, 53, 43], ⟨247, true, (476/3125)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [68, 83, 84, 1, 55, 52, 23], ⟨37, true, (75171/200000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [69, 84, 85, 2, 13, 7, 103], ⟨67, true, (56269/500000)⟩⟩]
def state73 : List Endpoint := [⟨67, true, (56269/500000)⟩, ⟨37, true, (75171/200000)⟩, ⟨247, true, (476/3125)⟩, ⟨157, true, (72187/500000)⟩, ⟨57, true, (82421/500000)⟩, ⟨346, true, (98301/500000)⟩, ⟨146, false, (298493/500000)⟩, ⟨17, true, (213179/1000000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def kept74 : List Endpoint := [⟨67, true, (56269/500000)⟩, ⟨37, true, (75171/200000)⟩, ⟨247, true, (476/3125)⟩, ⟨157, true, (72187/500000)⟩, ⟨57, true, (82421/500000)⟩, ⟨346, true, (98301/500000)⟩, ⟨146, false, (298493/500000)⟩, ⟨17, true, (213179/1000000)⟩, ⟨16, true, (3139/25000)⟩, ⟨569, true, (256807/1000000)⟩, ⟨278, true, (2339/12500)⟩, ⟨678, true, (139611/1000000)⟩, ⟨467, true, (109843/1000000)⟩, ⟨356, false, (513929/1000000)⟩, ⟨146, true, (40419/100000)⟩, ⟨234, true, (129147/1000000)⟩, ⟨29, true, (122029/1000000)⟩, ⟨279, true, (17163/50000)⟩, ⟨235, true, (72387/200000)⟩, ⟨38, true, (173219/500000)⟩, ⟨28, true, (12151/40000)⟩, ⟨89, true, (57099/200000)⟩, ⟨368, true, (80219/500000)⟩, ⟨78, true, (47699/250000)⟩, ⟨46, true, (13231/100000)⟩, ⟨149, true, (27079/250000)⟩, ⟨356, true, (326821/1000000)⟩, ⟨249, true, (141937/200000)⟩, ⟨148, true, (302627/1000000)⟩, ⟨478, true, (116627/1000000)⟩, ⟨158, false, (164372971247/250000000000)⟩, ⟨489, false, (97427609931/200000000000)⟩, ⟨134, false, (13149103953/15625000000)⟩, ⟨259, false, (139671/200000)⟩, ⟨249, false, (873249/1000000)⟩, ⟨124, false, (861566765497/1000000000000)⟩, ⟨58, false, (390288282333/500000000000)⟩, ⟨14, false, (366859/500000)⟩, ⟨38, false, (2990626471309/5500000000000)⟩, ⟨35, false, (412553/500000)⟩, ⟨34, false, (374817083537/500000000000)⟩, ⟨28, false, (5326035051149/11000000000000)⟩, ⟨25, false, (626640125521/1000000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (155339775757/1000000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (541610239047/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (87447/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked74 : references state73 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 20, 23, 25, 26, 30, 32, 34, 35, 37, 50, 55, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept74 := by decide +kernel

def steps74 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [30, 43, 44, 3, 26, 51, 22], ⟨367, true, (140881/1000000)⟩⟩, ⟨.polynomial 74, [28, 32], ⟨289, true, (6903/15625)⟩⟩, ⟨.polynomial 48, [2, 47], ⟨35, true, (178097/250000)⟩⟩, ⟨.polynomial 49, [60, 15], ⟨124, true, (709693/1000000)⟩⟩, ⟨.polynomial 50, [61, 16], ⟨249, true, (709693/1000000)⟩⟩, ⟨.polynomial 52, [70, 5, 62], ⟨27, true, (149269/500000)⟩⟩, ⟨.polynomial 53, [70, 30, 11], ⟨34, true, (52739/125000)⟩⟩, ⟨.polynomial 75, [46, 8, 59], ⟨57, false, (356251/1000000)⟩⟩]
def state74 : List Endpoint := [⟨57, false, (356251/1000000)⟩, ⟨34, true, (52739/125000)⟩, ⟨27, true, (149269/500000)⟩, ⟨249, true, (709693/1000000)⟩, ⟨124, true, (709693/1000000)⟩, ⟨35, true, (178097/250000)⟩, ⟨289, true, (6903/15625)⟩, ⟨367, true, (140881/1000000)⟩] ++ kept74
theorem checked74 : replayWithCorners facts clauses kept74 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 54, [72, 16, 59], ⟨13, true, (7789/25000)⟩⟩, ⟨.polynomial 56, [72, 16, 56], ⟨14, true, (399179/1000000)⟩⟩, ⟨.polynomial 76, [14, 33, 54], ⟨58, true, (224319/500000)⟩⟩, ⟨.polynomial 58, [13, 70, 60], ⟨245, true, (4229/12500)⟩⟩, ⟨.polynomial 59, [71, 22, 56], ⟨258, true, (1166/3125)⟩⟩, ⟨.polynomial 60, [73, 69, 22], ⟨259, true, (442807/1000000)⟩⟩, ⟨.polynomial 62, [66, 13, 59], ⟨356, true, (326881/1000000)⟩⟩, ⟨.polynomial 86, [64, 27, 60], ⟨456, true, (295843/1000000)⟩⟩]
def state75 : List Endpoint := [⟨456, true, (295843/1000000)⟩, ⟨356, true, (326881/1000000)⟩, ⟨259, true, (442807/1000000)⟩, ⟨258, true, (1166/3125)⟩, ⟨245, true, (4229/12500)⟩, ⟨58, true, (224319/500000)⟩, ⟨14, true, (399179/1000000)⟩, ⟨13, true, (7789/25000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 65, [61, 60, 27], ⟨568, true, (325611/1000000)⟩⟩, ⟨.polynomial 1, [14, 78, 81, 6, 55], ⟨56, true, (7943/40000)⟩⟩, ⟨.polynomial 2, [6, 74, 13, 78, 51], ⟨246, true, (139563/1000000)⟩⟩, ⟨.polynomial 3, [16, 73, 38, 74, 59], ⟨358, true, (33841/200000)⟩⟩, ⟨.polynomial 68, [11, 0, 39, 73, 59], ⟨138, true, (145649/500000)⟩⟩, ⟨.polynomial 6, [14, 49, 11, 75, 53], ⟨48, true, (195837/1000000)⟩⟩, ⟨.polynomial 7, [37, 50, 18, 76, 54], ⟨248, true, (124871/1000000)⟩⟩, ⟨.polynomial 69, [19, 35, 4, 70, 29], ⟨247, true, (76161/500000)⟩⟩]
def state76 : List Endpoint := [⟨247, true, (76161/500000)⟩, ⟨248, true, (124871/1000000)⟩, ⟨48, true, (195837/1000000)⟩, ⟨138, true, (145649/500000)⟩, ⟨358, true, (33841/200000)⟩, ⟨246, true, (139563/1000000)⟩, ⟨56, true, (7943/40000)⟩, ⟨568, true, (325611/1000000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 78, [0, 49, 19, 71, 59], ⟨479, true, (23939/250000)⟩⟩, ⟨.polynomial 8, [22, 70, 7, 77, 38], ⟨57, true, (82423/500000)⟩⟩, ⟨.polynomial 10, [92, 51, 88, 22, 63], ⟨129, true, (25921/250000)⟩⟩, ⟨.polynomial 79, [21, 79, 28, 86, 19], ⟨237, true, (176051/1000000)⟩⟩, ⟨.polynomial 13, [23, 74, 1, 76, 61], ⟨149, true, (108317/1000000)⟩⟩, ⟨.polynomial 14, [89, 48, 12, 96, 16, 93, 68], ⟨268, true, (117803/1000000)⟩⟩, ⟨.polynomial 71, [58, 31, 9, 93, 84, 37, 62], ⟨78, true, (190911/1000000)⟩⟩, ⟨.polynomial 22, [88, 52, 48, 92, 87, 0, 72], ⟨679, true, (157437/1000000)⟩⟩]
def state77 : List Endpoint := [⟨679, true, (157437/1000000)⟩, ⟨78, true, (190911/1000000)⟩, ⟨268, true, (117803/1000000)⟩, ⟨149, true, (108317/1000000)⟩, ⟨237, true, (176051/1000000)⟩, ⟨129, true, (25921/250000)⟩, ⟨57, true, (82423/500000)⟩, ⟨479, true, (23939/250000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 24, [96, 19, 93, 50, 51, 92, 74], ⟨368, true, (20063/125000)⟩⟩, ⟨.polynomial 87, [83, 89, 47, 19, 17, 6, 67], ⟨156, true, (128313/500000)⟩⟩, ⟨.polynomial 81, [54, 5, 32, 24, 50, 62, 69], ⟨89, true, (285743/1000000)⟩⟩, ⟨.polynomial 26, [32, 64, 15, 98, 54, 84, 71], ⟨347, true, (167873/1000000)⟩⟩, ⟨.polynomial 82, [90, 44, 14, 87, 55, 50, 76], ⟨168, true, (113333/500000)⟩⟩, ⟨.polynomial 30, [102, 98, 7], ⟨28, true, (303803/1000000)⟩⟩, ⟨.polynomial 33, [102, 99, 5], ⟨38, true, (43313/125000)⟩⟩, ⟨.polynomial 72, [13, 8, 83], ⟨58, true, (448757/1000000)⟩⟩]
def state78 : List Endpoint := [⟨58, true, (448757/1000000)⟩, ⟨38, true, (43313/125000)⟩, ⟨28, true, (303803/1000000)⟩, ⟨168, true, (113333/500000)⟩, ⟨347, true, (167873/1000000)⟩, ⟨89, true, (285743/1000000)⟩, ⟨156, true, (128313/500000)⟩, ⟨368, true, (20063/125000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def kept79 : List Endpoint := [⟨58, true, (448757/1000000)⟩, ⟨38, true, (43313/125000)⟩, ⟨28, true, (303803/1000000)⟩, ⟨168, true, (113333/500000)⟩, ⟨347, true, (167873/1000000)⟩, ⟨89, true, (285743/1000000)⟩, ⟨156, true, (128313/500000)⟩, ⟨368, true, (20063/125000)⟩, ⟨679, true, (157437/1000000)⟩, ⟨78, true, (190911/1000000)⟩, ⟨268, true, (117803/1000000)⟩, ⟨237, true, (176051/1000000)⟩, ⟨129, true, (25921/250000)⟩, ⟨479, true, (23939/250000)⟩, ⟨247, true, (76161/500000)⟩, ⟨248, true, (124871/1000000)⟩, ⟨358, true, (33841/200000)⟩, ⟨246, true, (139563/1000000)⟩, ⟨356, true, (326881/1000000)⟩, ⟨259, true, (442807/1000000)⟩, ⟨14, true, (399179/1000000)⟩, ⟨13, true, (7789/25000)⟩, ⟨124, true, (709693/1000000)⟩, ⟨35, true, (178097/250000)⟩, ⟨367, true, (140881/1000000)⟩, ⟨17, true, (213179/1000000)⟩, ⟨467, true, (109843/1000000)⟩, ⟨148, true, (302627/1000000)⟩, ⟨478, true, (116627/1000000)⟩, ⟨158, false, (164372971247/250000000000)⟩, ⟨134, false, (13149103953/15625000000)⟩, ⟨249, false, (873249/1000000)⟩, ⟨124, false, (861566765497/1000000000000)⟩, ⟨14, false, (366859/500000)⟩, ⟨38, false, (2990626471309/5500000000000)⟩, ⟨35, false, (412553/500000)⟩, ⟨34, false, (374817083537/500000000000)⟩, ⟨28, false, (5326035051149/11000000000000)⟩, ⟨25, false, (626640125521/1000000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (155339775757/1000000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (541610239047/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (87447/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked79 : references state78 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 16, 17, 20, 21, 25, 26, 30, 31, 36, 37, 39, 47, 52, 68, 69, 70, 72, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept79 := by decide +kernel

def steps79 : List Step := [⟨.polynomial 35, [11, 55, 48], ⟨235, true, (362051/1000000)⟩⟩, ⟨.polynomial 39, [55, 11, 4], ⟨128, true, (437469/1000000)⟩⟩, ⟨.polynomial 40, [55, 54, 10], ⟨279, true, (343437/1000000)⟩⟩, ⟨.polynomial 85, [29, 16, 11], ⟨469, true, (90759/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [41, 14, 61, 65, 24, 26, 31], ⟨146, true, (80861/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [39, 12, 62, 65, 28, 5], ⟨56, true, (39719/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [40, 13, 63, 66, 41, 22], ⟨356, false, (128481/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [41, 14, 64, 67, 66, 11, 35], ⟨467, true, (54923/500000)⟩⟩]
def state79 : List Endpoint := [⟨467, true, (54923/500000)⟩, ⟨356, false, (128481/250000)⟩, ⟨56, true, (39719/200000)⟩, ⟨146, true, (80861/200000)⟩, ⟨469, true, (90759/250000)⟩, ⟨279, true, (343437/1000000)⟩, ⟨128, true, (437469/1000000)⟩, ⟨235, true, (362051/1000000)⟩] ++ kept79
theorem checked79 : replayWithCorners facts clauses kept79 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 2,8, false⟩, [41, 51, 33, 67, 10, 23, 6], ⟨278, true, (187173/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [41, 4, 63, 26, 28, 53, 51], ⟨569, true, (4018/15625)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [41, 6, 62, 27, 72, 30, 68], ⟨16, true, (125607/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [42, 24, 8, 25, 73, 31, 69], ⟨17, true, (26677/125000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [5, 53, 36, 60, 35, 6], ⟨57, true, (41213/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [6, 54, 37, 61, 62, 19], ⟨157, true, (144449/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [43, 53, 54, 0, 37, 35, 15], ⟨37, true, (93983/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [44, 54, 55, 1, 9, 4, 72], ⟨67, true, (28137/250000)⟩⟩]
def state80 : List Endpoint := [⟨67, true, (28137/250000)⟩, ⟨37, true, (93983/250000)⟩, ⟨157, true, (144449/1000000)⟩, ⟨57, true, (41213/250000)⟩, ⟨17, true, (26677/125000)⟩, ⟨16, true, (125607/1000000)⟩, ⟨569, true, (4018/15625)⟩, ⟨278, true, (187173/1000000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [45, 55, 56, 2, 34, 63, 23], ⟨367, true, (8807/62500)⟩⟩, ⟨.polynomial 48, [1, 58], ⟨35, true, (356199/500000)⟩⟩, ⟨.polynomial 49, [71, 10], ⟨124, true, (11089/15625)⟩⟩, ⟨.polynomial 50, [72, 11], ⟨249, true, (11089/15625)⟩⟩, ⟨.polynomial 52, [81, 4, 73], ⟨27, true, (74637/250000)⟩⟩, ⟨.polynomial 75, [56, 6, 69], ⟨57, false, (178087/500000)⟩⟩, ⟨.polynomial 54, [82, 11, 69], ⟨13, true, (311607/1000000)⟩⟩, ⟨.polynomial 76, [10, 32, 63], ⟨58, true, (448763/1000000)⟩⟩]
def state81 : List Endpoint := [⟨58, true, (448763/1000000)⟩, ⟨13, true, (311607/1000000)⟩, ⟨57, false, (178087/500000)⟩, ⟨27, true, (74637/250000)⟩, ⟨249, true, (11089/15625)⟩, ⟨124, true, (11089/15625)⟩, ⟨35, true, (356199/500000)⟩, ⟨367, true, (8807/62500)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def kept82 : List Endpoint := [⟨58, true, (448763/1000000)⟩, ⟨13, true, (311607/1000000)⟩, ⟨57, false, (178087/500000)⟩, ⟨27, true, (74637/250000)⟩, ⟨249, true, (11089/15625)⟩, ⟨124, true, (11089/15625)⟩, ⟨35, true, (356199/500000)⟩, ⟨367, true, (8807/62500)⟩, ⟨37, true, (93983/250000)⟩, ⟨17, true, (26677/125000)⟩, ⟨569, true, (4018/15625)⟩, ⟨278, true, (187173/1000000)⟩, ⟨467, true, (54923/500000)⟩, ⟨146, true, (80861/200000)⟩, ⟨279, true, (343437/1000000)⟩, ⟨235, true, (362051/1000000)⟩, ⟨38, true, (43313/125000)⟩, ⟨89, true, (285743/1000000)⟩, ⟨129, true, (25921/250000)⟩, ⟨148, true, (302627/1000000)⟩, ⟨158, false, (164372971247/250000000000)⟩, ⟨134, false, (13149103953/15625000000)⟩, ⟨249, false, (873249/1000000)⟩, ⟨38, false, (2990626471309/5500000000000)⟩, ⟨35, false, (412553/500000)⟩, ⟨34, false, (374817083537/500000000000)⟩, ⟨28, false, (5326035051149/11000000000000)⟩, ⟨25, false, (626640125521/1000000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (155339775757/1000000000000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (541610239047/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (87447/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked82 : references state81 [0, 1, 2, 3, 4, 5, 6, 7, 9, 12, 14, 15, 16, 19, 21, 23, 25, 29, 36, 51, 53, 54, 55, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 69, 70, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 87] = some kept82 := by decide +kernel

def steps82 : List Step := [⟨.polynomial 59, [41, 11, 29], ⟨258, true, (373173/1000000)⟩⟩, ⟨.polynomial 60, [43, 40, 11], ⟨259, true, (27697/62500)⟩⟩, ⟨.polynomial 62, [37, 9, 32], ⟨356, true, (5108/15625)⟩⟩, ⟨.polynomial 86, [36, 15, 33], ⟨456, true, (147923/500000)⟩⟩, ⟨.polynomial 1, [10, 47, 50, 4, 27], ⟨56, true, (99299/500000)⟩⟩, ⟨.polynomial 3, [11, 42, 21, 43, 30], ⟨358, true, (169221/1000000)⟩⟩, ⟨.polynomial 68, [7, 0, 22, 42, 30], ⟨138, true, (291357/1000000)⟩⟩, ⟨.polynomial 79, [10, 42, 15, 48, 9], ⟨237, true, (11007/62500)⟩⟩]
def state82 : List Endpoint := [⟨237, true, (11007/62500)⟩, ⟨138, true, (291357/1000000)⟩, ⟨358, true, (169221/1000000)⟩, ⟨56, true, (99299/500000)⟩, ⟨456, true, (147923/500000)⟩, ⟨356, true, (5108/15625)⟩, ⟨259, true, (27697/62500)⟩, ⟨258, true, (373173/1000000)⟩] ++ kept82
theorem checked82 : replayWithCorners facts clauses kept82 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 71, [27, 16, 1, 53, 45, 17, 29], ⟨78, true, (190971/1000000)⟩⟩, ⟨.polynomial 22, [49, 26, 23, 52, 48, 0, 35], ⟨679, true, (15753/100000)⟩⟩, ⟨.polynomial 24, [56, 9, 53, 25, 26, 52, 37], ⟨368, true, (160539/1000000)⟩⟩, ⟨.polynomial 87, [45, 50, 24, 9, 7, 29, 33], ⟨156, true, (51369/200000)⟩⟩, ⟨.polynomial 88, [59, 7, 54], ⟨25, true, (192299/500000)⟩⟩, ⟨.polynomial 33, [59, 56, 2], ⟨38, true, (346539/1000000)⟩⟩, ⟨.polynomial 35, [6, 55, 49], ⟨235, true, (5658/15625)⟩⟩, ⟨.polynomial 40, [55, 54, 5], ⟨279, true, (34353/100000)⟩⟩]
def state83 : List Endpoint := [⟨279, true, (34353/100000)⟩, ⟨235, true, (5658/15625)⟩, ⟨38, true, (346539/1000000)⟩, ⟨25, true, (192299/500000)⟩, ⟨156, true, (51369/200000)⟩, ⟨368, true, (160539/1000000)⟩, ⟨679, true, (15753/100000)⟩, ⟨78, true, (190971/1000000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def kept84 : List Endpoint := [⟨279, true, (34353/100000)⟩, ⟨235, true, (5658/15625)⟩, ⟨38, true, (346539/1000000)⟩, ⟨25, true, (192299/500000)⟩, ⟨156, true, (51369/200000)⟩, ⟨368, true, (160539/1000000)⟩, ⟨358, true, (169221/1000000)⟩, ⟨356, true, (5108/15625)⟩, ⟨259, true, (27697/62500)⟩, ⟨13, true, (311607/1000000)⟩, ⟨249, true, (11089/15625)⟩, ⟨124, true, (11089/15625)⟩, ⟨35, true, (356199/500000)⟩, ⟨367, true, (8807/62500)⟩, ⟨148, true, (302627/1000000)⟩, ⟨158, false, (164372971247/250000000000)⟩, ⟨38, false, (2990626471309/5500000000000)⟩, ⟨35, false, (412553/500000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (541610239047/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked84 : references state83 [0, 1, 2, 3, 4, 5, 10, 13, 14, 17, 20, 21, 22, 23, 35, 36, 39, 40, 44, 45, 46, 47, 48, 51, 52, 53, 55, 56, 57, 59, 60, 62, 64] = some kept84 := by decide +kernel

def steps84 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [16, 5, 29, 31, 17, 6], ⟨356, false, (513921/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [0, 21, 14, 24, 25, 5], ⟨157, true, (144489/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [17, 20, 21, 0, 14, 11, 4], ⟨37, true, (187987/500000)⟩⟩]
def state84 : List Endpoint := [⟨37, true, (187987/500000)⟩, ⟨157, true, (144489/1000000)⟩, ⟨356, false, (513921/1000000)⟩] ++ kept84
theorem checked84 : replayWithCorners facts clauses kept84 steps84 = some state84 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-346539/1000000),[])]
def factor2 : Polynomial := [(1,[2]), (-1,[0, 2]), (1,[0, 4]), ((-356199/500000),[])]
def factor3 : Polynomial := [(1,[2]), (-1,[1]), ((-5658/15625),[])]
def factor4 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-11089/15625),[])]
def factor5 : Polynomial := [(1,[5]), (-1,[1, 5]), (1,[1, 3]), ((-11089/15625),[])]
def factor6 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-27697/62500),[])]
def factor7 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor8 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-302627/1000000),[])]
def factor9 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[6, 9]), (1,[1, 9]), (1,[7, 8]), (-1,[1, 7]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-93/1000),[])]
def factor16 : Polynomial := [(-1,[8, 11]), (1,[5, 8]), (1,[9, 10]), (-1,[5, 10]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8]), ((-187987/500000),[])]
def factor18 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-34353/100000),[])]
def factor19 : Polynomial := [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2]), ((-5108/15625),[])]
def factor20 : Polynomial := [(1,[2]),(-1,[4])]
def factor21 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[7]), (-1,[0])]
def factor26 : Polynomial := [(1,[4]),(-1,[3])]
def factor27 : Polynomial := [(1,[1]), (-1,[0, 1]), (1,[0, 4]), ((-192299/500000),[])]
def factor28 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
namespace CoordinateRelation29
def rel : Relation := Relation.quad (0,2,7,5) [6] false
end CoordinateRelation29
def factor29 : Polynomial := [(1,[1, 9]), (-1,[0, 1]), (-1,[4, 9]), (1,[0, 4]), (1,[8]), ((-449/1000),[])]
def factor30 : Polynomial := [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30]
theorem coordinateFactors_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state84, e.Holds (areaVars W)) :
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
  · have he := hb (⟨38, true, (346539/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((346539/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨35, true, (356199/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change (((356199/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,5)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (5658/15625)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((5658/15625):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (11089/15625)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((11089/15625):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨124, true, (11089/15625)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,1) true hs (by decide) (by decide +kernel)
    change (((11089/15625):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,1)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (27697/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((27697/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨148, true, (302627/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((302627/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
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
  · have he := hb (⟨267, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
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
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨178, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,8)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨37, true, (187987/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,7) true hs (by decide) (by decide +kernel)
    change (((187987/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (34353/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((34353/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, true, (5108/15625)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)
    change (((5108/15625):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.order.2
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.contact_order
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := hb (⟨25, true, (192299/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,5) true hs (by decide) (by decide +kernel)
    change (((192299/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,5)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,7,5) [6] false (by decide +kernel)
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
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((146099/1000000),(163063/500000)), ((161437/1000000),(55627/125000)), ((331183/500000),(797989/1000000)), ((631459/1000000),(797989/1000000)), ((631459/1000000),(797989/1000000)), ((631569/1000000),(861137/1000000)), ((243619/1000000),(112591/250000)), ((176729/1000000),(163063/500000)), ((121711/250000),(142357/200000)), ((102529/200000),(743577/1000000)), ((922643/1000000),1), ((346759/1000000),(508839/1000000)), ((130063/1000000),(45497/125000)), ((407199/500000),1)]

def box0 : Box := [((13317/100000),(393577/1000000)), ((126751/1000000),(231497/500000)), ((39953/62500),(412553/500000)), ((531669/1000000),(412553/500000)), ((569903/1000000),(412553/500000)), ((38137/62500),(866859/1000000)), ((219603/1000000),(501727/1000000)), ((164739/1000000),(393577/1000000)), ((449741/1000000),(733673/1000000)), ((415497/1000000),(378121/500000)), ((214841/250000),1), ((315999/1000000),(31657/55000)), ((126751/1000000),(434373/1000000)), ((50309/62500),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(13317/100000)⟩, ⟨1,11,true,(315999/1000000)⟩, ⟨2,2,true,(39953/62500)⟩, ⟨3,1,false,(231497/500000)⟩, ⟨4,12,false,(434373/1000000)⟩, ⟨4,13,true,(50309/62500)⟩, ⟨5,5,true,(38137/62500)⟩, ⟨6,4,true,(569903/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRppmpmppp.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((13317/100000),(393577/1000000)), ((126751/1000000),(231497/500000)), ((39953/62500),(51083/62500)), ((587983/1000000),(412553/500000)), ((569903/1000000),(412553/500000)), ((38137/62500),(86683/100000)), ((219603/1000000),(501727/1000000)), ((164739/1000000),(393577/1000000)), ((449741/1000000),(733673/1000000)), ((415497/1000000),(378121/500000)), ((890121/1000000),1), ((315999/1000000),(527067/1000000)), ((126751/1000000),(190977/500000)), ((50309/62500),1)]
def cutGroup1 : List Cut := [⟨6,12,false,(190977/500000)⟩, ⟨7,2,false,(51083/62500)⟩, ⟨7,3,true,(573793/1000000)⟩, ⟨7,10,true,(890121/1000000)⟩, ⟨7,11,false,(35457/62500)⟩, ⟨8,3,true,(587983/1000000)⟩, ⟨8,11,false,(527067/1000000)⟩, ⟨9,5,false,(86683/100000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((13317/100000),(393577/1000000)), ((126751/1000000),(231497/500000)), ((39953/62500),(51083/62500)), ((587983/1000000),(412553/500000)), ((569903/1000000),(412553/500000)), ((38137/62500),(86683/100000)), ((219751/1000000),(99113/200000)), ((166211/1000000),(36673/100000)), ((449741/1000000),(730201/1000000)), ((474199/1000000),(377533/500000)), ((890121/1000000),1), ((315999/1000000),(527067/1000000)), ((126751/1000000),(190977/500000)), ((50309/62500),1)]
def cutGroup2 : List Cut := [⟨10,6,false,(99113/200000)⟩, ⟨11,9,false,(377533/500000)⟩, ⟨12,7,true,(166211/1000000)⟩, ⟨13,7,false,(36673/100000)⟩, ⟨14,6,true,(219751/1000000)⟩, ⟨15,8,false,(730201/1000000)⟩, ⟨16,9,true,(236667/500000)⟩, ⟨17,9,true,(474199/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((134669/1000000),(36673/100000)), ((127281/1000000),(231497/500000)), ((39953/62500),(51083/62500)), ((587983/1000000),(412553/500000)), ((569903/1000000),(51083/62500)), ((38137/62500),(865331/1000000)), ((219751/1000000),(493269/1000000)), ((166211/1000000),(36673/100000)), ((470281/1000000),(730201/1000000)), ((474199/1000000),(377533/500000)), ((890121/1000000),1), ((315999/1000000),(527067/1000000)), ((127281/1000000),(190977/500000)), ((50309/62500),1)]
def cutGroup3 : List Cut := [⟨18,8,true,(470281/1000000)⟩, ⟨19,6,false,(493269/1000000)⟩, ⟨20,4,false,(51083/62500)⟩, ⟨21,0,true,(134669/1000000)⟩, ⟨22,5,false,(865331/1000000)⟩, ⟨23,12,true,(127281/1000000)⟩, ⟨24,1,true,(127281/1000000)⟩, ⟨25,0,false,(36673/100000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((134773/1000000),(36673/100000)), ((134001/1000000),(28451/62500)), ((40727/62500),(51083/62500)), ((587983/1000000),(51083/62500)), ((587983/1000000),(51083/62500)), ((38137/62500),(865331/1000000)), ((219751/1000000),(493269/1000000)), ((166211/1000000),(36673/100000)), ((470281/1000000),(730201/1000000)), ((474199/1000000),(377533/500000)), ((890121/1000000),1), ((41893/125000),(527067/1000000)), ((127299/1000000),(190977/500000)), ((50309/62500),1)]
def cutGroup4 : List Cut := [⟨26,3,false,(51083/62500)⟩, ⟨26,4,true,(587983/1000000)⟩, ⟨0,0,true,(134773/1000000)⟩, ⟨27,1,true,(134001/1000000)⟩, ⟨1,11,true,(41893/125000)⟩, ⟨2,2,true,(40727/62500)⟩, ⟨28,12,true,(127299/1000000)⟩, ⟨3,1,false,(28451/62500)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((134773/1000000),(36673/100000)), ((134001/1000000),(28451/62500)), ((40727/62500),(100891/125000)), ((614787/1000000),(51083/62500)), ((587983/1000000),(51083/62500)), ((619759/1000000),(865331/1000000)), ((219751/1000000),(493269/1000000)), ((166211/1000000),(36673/100000)), ((470281/1000000),(730201/1000000)), ((474199/1000000),(377533/500000)), ((181653/200000),1), ((41893/125000),(103821/200000)), ((127299/1000000),(11693/31250)), ((810743/1000000),1)]
def cutGroup5 : List Cut := [⟨4,13,true,(810743/1000000)⟩, ⟨5,5,true,(619759/1000000)⟩, ⟨6,12,false,(11693/31250)⟩, ⟨7,2,false,(100891/125000)⟩, ⟨7,3,true,(602103/1000000)⟩, ⟨7,10,true,(181653/200000)⟩, ⟨8,3,true,(614787/1000000)⟩, ⟨8,11,false,(103821/200000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((134773/1000000),(36673/100000)), ((134001/1000000),(28451/62500)), ((40727/62500),(100891/125000)), ((614787/1000000),(51083/62500)), ((587983/1000000),(51083/62500)), ((619759/1000000),(108153/125000)), ((56171/250000),(471761/1000000)), ((85611/500000),(69123/200000)), ((470281/1000000),(28871/40000)), ((19839/40000),(7497/10000)), ((181653/200000),1), ((41893/125000),(103821/200000)), ((127299/1000000),(11693/31250)), ((810743/1000000),1)]
def cutGroup6 : List Cut := [⟨9,5,false,(108153/125000)⟩, ⟨10,6,false,(471761/1000000)⟩, ⟨11,9,false,(7497/10000)⟩, ⟨12,7,true,(85611/500000)⟩, ⟨13,7,false,(69123/200000)⟩, ⟨14,6,true,(56171/250000)⟩, ⟨15,8,false,(28871/40000)⟩, ⟨16,9,true,(19839/40000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((138161/1000000),(69123/200000)), ((134001/1000000),(28451/62500)), ((40727/62500),(100891/125000)), ((614787/1000000),(100891/125000)), ((614787/1000000),(100891/125000)), ((619759/1000000),(863201/1000000)), ((56171/250000),(471761/1000000)), ((85611/500000),(69123/200000)), ((236253/500000),(28871/40000)), ((19839/40000),(7497/10000)), ((181653/200000),1), ((41893/125000),(103821/200000)), ((32067/250000),(11693/31250)), ((810743/1000000),1)]
def cutGroup7 : List Cut := [⟨18,8,true,(236253/500000)⟩, ⟨20,4,false,(100891/125000)⟩, ⟨21,0,true,(138161/1000000)⟩, ⟨22,5,false,(863201/1000000)⟩, ⟨23,12,true,(32067/250000)⟩, ⟨25,0,false,(69123/200000)⟩, ⟨26,3,false,(100891/125000)⟩, ⟨26,4,true,(614787/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((138161/1000000),(69123/200000)), ((161437/1000000),(55627/125000)), ((331183/500000),(100891/125000)), ((614787/1000000),(100891/125000)), ((614787/1000000),(100891/125000)), ((631569/1000000),(863201/1000000)), ((56171/250000),(471761/1000000)), ((85611/500000),(69123/200000)), ((472993/1000000),(28871/40000)), ((19839/40000),(7497/10000)), ((181653/200000),1), ((346759/1000000),(103821/200000)), ((32067/250000),(7421/20000)), ((407199/500000),1)]
def cutGroup8 : List Cut := [⟨29,8,true,(472993/1000000)⟩, ⟨27,1,true,(161437/1000000)⟩, ⟨1,11,true,(346759/1000000)⟩, ⟨2,2,true,(331183/500000)⟩, ⟨3,1,false,(55627/125000)⟩, ⟨4,12,false,(7421/20000)⟩, ⟨4,13,true,(407199/500000)⟩, ⟨5,5,true,(631569/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((138161/1000000),(69123/200000)), ((161437/1000000),(55627/125000)), ((331183/500000),(797989/1000000)), ((631459/1000000),(100891/125000)), ((614787/1000000),(100891/125000)), ((631569/1000000),(431503/500000)), ((56171/250000),(112591/250000)), ((85611/500000),(69123/200000)), ((472993/1000000),(28871/40000)), ((19839/40000),(7497/10000)), ((922643/1000000),1), ((346759/1000000),(508839/1000000)), ((32067/250000),(45497/125000)), ((407199/500000),1)]
def cutGroup9 : List Cut := [⟨6,12,false,(45497/125000)⟩, ⟨7,2,false,(797989/1000000)⟩, ⟨7,3,true,(124441/200000)⟩, ⟨7,10,true,(922643/1000000)⟩, ⟨8,3,true,(631459/1000000)⟩, ⟨8,11,false,(508839/1000000)⟩, ⟨9,5,false,(431503/500000)⟩, ⟨10,6,false,(112591/250000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((138161/1000000),(69123/200000)), ((161437/1000000),(55627/125000)), ((331183/500000),(797989/1000000)), ((631459/1000000),(100891/125000)), ((614787/1000000),(100891/125000)), ((631569/1000000),(431503/500000)), ((243619/1000000),(112591/250000)), ((176729/1000000),(163063/500000)), ((121711/250000),(142357/200000)), ((102529/200000),(743577/1000000)), ((922643/1000000),1), ((346759/1000000),(508839/1000000)), ((32067/250000),(45497/125000)), ((407199/500000),1)]
def cutGroup10 : List Cut := [⟨11,9,false,(743577/1000000)⟩, ⟨12,7,true,(176729/1000000)⟩, ⟨13,7,false,(163063/500000)⟩, ⟨14,6,true,(243619/1000000)⟩, ⟨15,8,false,(142357/200000)⟩, ⟨16,9,true,(102529/200000)⟩, ⟨18,8,true,(480303/1000000)⟩, ⟨30,8,true,(121711/250000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def cutGroup11 : List Cut := [⟨20,4,false,(797989/1000000)⟩, ⟨21,0,true,(146099/1000000)⟩, ⟨22,5,false,(861137/1000000)⟩, ⟨23,12,true,(130063/1000000)⟩, ⟨25,0,false,(163063/500000)⟩, ⟨26,3,false,(797989/1000000)⟩, ⟨26,4,true,(631459/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hbox : BoundsRppmpmppp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state84, e.Holds (areaVars W)) :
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

theorem phaseOne_box (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRppmpmppp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hACP hAEP hAPR hBHP hBPS hCFQ hCQS hHQR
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
  have hkept8 := retain_endpoints hstate7 retainChecked8
  have hstate8 := replayWithCorners_sound hs hx hr hkept8 checked8
  have hstate9 := replayWithCorners_sound hs hx hr hstate8 checked9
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
  have hkept38 := retain_endpoints hstate37 retainChecked38
  have hstate38 := replayWithCorners_sound hs hx hr hkept38 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hkept43 := retain_endpoints hstate42 retainChecked43
  have hstate43 := replayWithCorners_sound hs hx hr hkept43 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hkept47 := retain_endpoints hstate46 retainChecked47
  have hstate47 := replayWithCorners_sound hs hx hr hkept47 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hkept52 := retain_endpoints hstate51 retainChecked52
  have hstate52 := replayWithCorners_sound hs hx hr hkept52 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hkept56 := retain_endpoints hstate55 retainChecked56
  have hstate56 := replayWithCorners_sound hs hx hr hkept56 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hkept61 := retain_endpoints hstate60 retainChecked61
  have hstate61 := replayWithCorners_sound hs hx hr hkept61 checked61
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
  have hkept82 := retain_endpoints hstate81 retainChecked82
  have hstate82 := replayWithCorners_sound hs hx hr hkept82 checked82
  have hstate83 := replayWithCorners_sound hs hx hr hstate82 checked83
  have hkept84 := retain_endpoints hstate83 retainChecked84
  have hstate84 := replayWithCorners_sound hs hx hr hkept84 checked84
  exact coordinate_bounds p hbox hs hstate84


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (2,5,6) true, Bracket.fact (2,5,7) false, Bracket.fact (0,4,7) true, Bracket.fact (6,8,9) true, Bracket.fact (1,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) false] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) true :: Bracket.fact (1,7,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-141158165149/500000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-97284826729/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,6,9) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-10509519253/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,7,8) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-10721268549/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,7,9) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-63638123863/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,1,7) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((12490150579/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,6,8) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-6819413889/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,7,8) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((-9451173793/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,7,9) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-100961211859/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (3,5,6) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (3,6,9) false) := by
    apply Bracket.fact_intro (3,6,9) false
    have hl := p.domain.abs_clearance (a := 3) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 6 9 true
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((471921691/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (3,6,9) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-7634836499/25000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (4,1,6) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-73687244049/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb12 := (Bracket.fact (4,6,9) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((44809832681/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb13 := (Bracket.fact (4,7,9) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-254740932221/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (5,6,8) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-11097019133/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (5,7,8) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    apply Bracket.fact_intro (1,6,8) true
    have hl := p.domain.abs_clearance (a := 1) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((-153546675009/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb16 := (Bracket.fact (1,6,8) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-58095763873/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb17 := (Bracket.fact (6,8,9) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (0,4,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 4) (V 0) (V 1) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 4) (j := 0) (k := 1) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.1
      rw [← sarea_cycle (V 4) (V 0) (V 1)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 4 0 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,7)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (2,4,7)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (0,4,7) true
    change 0 < sarea (W 0) (W 4) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb18 := (Bracket.fact (0,4,7) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (2,5,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 1) (V 5) (V 0) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 1) (j := 5) (k := 0) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.1
      rw [sarea_cycle (V 0) (V 1) (V 5)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 5 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,0,7)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (0,2,7)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (2,5,7) false
    exact h
  let tb19 := (Bracket.fact (2,5,7) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (2,5,6) true) := by
    have hout : ¬ InTriangle (W 6) (V 5) (V 1) (V 4) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 5 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 5) (j := 1) (k := 4) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.2.1
      rw [← sarea_cycle (V 5) (V 1) (V 4)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 2 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,4,6)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (4,5,6)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (2,5,6) true
    change 0 < sarea (W 2) (W 5) (W 6)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb20 := (Bracket.fact (2,5,6) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  exact ht20

def seeds : List Endpoint := [⟨158, false, (59570624709/100000000000)⟩, ⟨138, false, (156946695733/250000000000)⟩, ⟨358, false, (353360686973/1000000000000)⟩, ⟨135, false, (797989/1000000)⟩, ⟨134, false, (102413738979/125000000000)⟩, ⟨345, false, (362297446023/1000000000000)⟩, ⟨127, false, (23758634633/40000000000)⟩, ⟨259, false, (333963/500000)⟩, ⟨125, false, (748974110301/1000000000000)⟩, ⟨249, false, (431799553443/500000000000)⟩, ⟨124, false, (212735644081/250000000000)⟩, ⟨245, false, (270881688951/500000000000)⟩, ⟨236, false, (12974759847/62500000000)⟩, ⟨58, false, (36359621853/50000000000)⟩, ⟨15, false, (285296229291/500000000000)⟩, ⟨14, false, (357519/500000)⟩, ⟨45, false, (6842700747/12500000000)⟩, ⟨38, false, (471928964157/1000000000000)⟩, ⟨36, false, (209457295739/1000000000000)⟩, ⟨13, false, (285296229291/500000000000)⟩, ⟨35, false, (797989/1000000)⟩, ⟨34, false, (702667483507/1000000000000)⟩, ⟨28, false, (50929526051/125000000000)⟩, ⟨27, false, (208951984563/500000000000)⟩, ⟨26, false, (18359426233/125000000000)⟩, ⟨25, false, (280064836299/500000000000)⟩, ⟨24, false, (67014073101/125000000000)⟩, ⟨23, false, (12974759847/62500000000)⟩, ⟨689, true, (58095763873/250000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (23786000889/250000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (350582717691/1000000000000)⟩, ⟨156, true, (141315761563/500000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨145, true, (44684593233/250000000000)⟩, ⟨368, true, (119512095451/1000000000000)⟩, ⟨138, true, (355437469777/1000000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (635750838741/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (63148122121/100000000000)⟩, ⟨345, true, (202011/1000000)⟩, ⟨279, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨128, true, (455967709907/1000000000000)⟩, ⟨126, true, (93/1000)⟩, ⟨258, true, (298020571653/1000000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨237, true, (445693563/4000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (2744952273/20000000000)⟩, ⟨89, true, (47999699501/125000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (281814845849/1000000000000)⟩, ⟨17, true, (37175772973/250000000000)⟩, ⟨58, true, (19037686593/40000000000)⟩, ⟨15, true, (192874731337/1000000000000)⟩, ⟨47, true, (93/1000)⟩, ⟨37, true, (141158165149/500000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (2922406011/6250000000)⟩, ⟨28, true, (279/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (59570624709/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((59570624709/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (156946695733/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((156946695733/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (353360686973/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((353360686973/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (797989/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((797989/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (102413738979/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((102413738979/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (362297446023/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((362297446023/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,7) false (23758634633/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 false
              [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5])] ((23758634633/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (333963/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((333963/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (748974110301/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((748974110301/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (431799553443/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((431799553443/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (212735644081/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((212735644081/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (270881688951/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((270881688951/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,6) true (12974759847/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 6 true
              [(1,[2, 7]), (-1,[1, 7])] ((12974759847/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (36359621853/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((36359621853/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (285296229291/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((285296229291/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (357519/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((357519/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (6842700747/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((6842700747/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (471928964157/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((471928964157/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,6) true (209457295739/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 true
              [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6])] ((209457295739/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (285296229291/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((285296229291/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (797989/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((797989/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (702667483507/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((702667483507/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (50929526051/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((50929526051/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,7) true (208951984563/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 7 true
              [(1,[1, 9]), (-1,[0, 1]), (1,[0, 8])] ((208951984563/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,6) true (18359426233/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 6 true
              [(1,[1, 7]), (-1,[0, 1]), (1,[0, 6])] ((18359426233/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (280064836299/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((280064836299/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (67014073101/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((67014073101/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,3) true (12974759847/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 3 true
              [(-1,[0, 1]), (1,[0, 2])] ((12974759847/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    floor_seed hs (6,8,9) true (58095763873/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
              [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-58095763873/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (1,6,7) true (23786000889/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 6 7 false
              [(-1,[6, 9]), (1,[5, 6]), (1,[7, 8]), (-1,[5, 8])] ((-23786000889/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (350582717691/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-350582717691/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (5,1,6) true (141315761563/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 6 false
              [(1,[4, 7]), (1,[5, 6]), (-1,[4, 5]), (-1,[6])] ((-141315761563/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (44684593233/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-44684593233/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,6,8) false (119512095451/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 6 8 true
              [(1,[6, 11]), (-1,[2, 11]), (-1,[7, 10]), (1,[2, 7])] ((-119512095451/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,1,8) false (355437469777/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 8 true
              [(-1,[2, 11]), (-1,[5, 10]), (1,[2, 5])] ((-355437469777/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (635750838741/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-635750838741/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (63148122121/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-63148122121/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (202011/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-202011/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,8) false (455967709907/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 true
              [(-1,[1, 11]), (-1,[5, 10]), (1,[1, 5])] ((-455967709907/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,8) false (298020571653/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 8 true
              [(1,[4, 11]), (-1,[1, 11]), (-1,[10]), (1,[1])] ((-298020571653/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,3,7) true (445693563/4000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 7 false
              [(-1,[2, 9]), (1,[1, 9])] ((-445693563/4000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,3,4) true (2744952273/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 false
              [(-1,[2, 3]), (1,[1, 3])] ((-2744952273/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,8,9) true (47999699501/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 false
              [(-1,[10, 13]), (1,[0, 10]), (1,[11, 12]), (-1,[0, 12])] ((-47999699501/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,1,8) false (281814845849/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 8 true
              [(-1,[5, 10]), (1,[0, 10])] ((-281814845849/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,1,7) false (37175772973/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 7 true
              [(-1,[5, 8]), (1,[0, 8])] ((-37175772973/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,5,8) false (19037686593/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-19037686593/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,5,1) true (192874731337/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 false
              [(-1,[4, 5]), (1,[0, 4])] ((-192874731337/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,7) true (141158165149/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
              [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-141158165149/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (2922406011/6250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-2922406011/6250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,8) 6
def clause : Clause := [[(1,[28]), (-1,[26]), (-1,[268]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.fan (2,8,9) 6
def clause : Clause := [[(1,[289]), (-1,[268]), (-1,[689]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (-1,[36, 58]), (1,[38, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨0,3,1,6,8⟩
def clause : Clause := [[(-1,[13, 68]), (-1,[36, 18]), (1,[38, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [[(-1,[245, 269]), (1,[246, 259]), (-1,[249, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨2,5,6,8,9⟩
def clause : Clause := [[(-1,[256, 289]), (-1,[258, 269]), (1,[259, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨3,0,5,7,8⟩
def clause : Clause := [[(1,[35, 378]), (-1,[37, 358]), (-1,[38, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 4 2 3 5 7
def clause : Clause := [[(-1,[235, 47]), (-1,[357, 24]), (-1,[257, 34]), (1,[237, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 6 3 4 1 8
def clause : Clause := [[(-1,[134, 68]), (-1,[148, 36]), (1,[138, 46]), (-1,[348, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 7 2 4 1 8
def clause : Clause := [[(1,[124, 78]), (-1,[148, 27]), (-1,[128, 47]), (-1,[248, 17])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 8 2 3 6 7
def clause : Clause := [[(-1,[236, 78]), (1,[367, 28]), (-1,[267, 38]), (-1,[237, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 0 8 2 5 6 9
def clause : Clause := [[(-1,[256, 89]), (1,[569, 28]), (-1,[269, 58]), (-1,[259, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 0 8 2 1 6 7
def clause : Clause := [[(-1,[126, 78]), (1,[167, 28]), (-1,[267, 18]), (-1,[127, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 0 8 2 6 7 9
def clause : Clause := [[(-1,[267, 89]), (1,[679, 28]), (-1,[279, 68]), (-1,[269, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 2 5 0 3 6 8
def clause : Clause := [[(-1,[36, 258]), (1,[368, 25]), (-1,[68, 235]), (-1,[38, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 2 5 0 4 1 7
def clause : Clause := [[(-1,[14, 257]), (-1,[147, 25]), (1,[17, 245]), (-1,[47, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 2 6 0 3 5 8
def clause : Clause := [[(1,[35, 268]), (-1,[358, 26]), (-1,[58, 236]), (-1,[38, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 2 6 3 1 7 8
def clause : Clause := [[(1,[137, 268]), (-1,[178, 236]), (-1,[378, 126]), (-1,[138, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 3 5 0 2 4 7
def clause : Clause := [[(-1,[24, 357]), (1,[247, 35]), (-1,[47, 235]), (-1,[27, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 3 5 0 2 7 8
def clause : Clause := [[(-1,[27, 358]), (1,[278, 35]), (-1,[78, 235]), (-1,[28, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 4 7 0 3 5 8
def clause : Clause := [[(-1,[35, 478]), (-1,[358, 47]), (1,[58, 347]), (-1,[38, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 5 7 0 3 6 8
def clause : Clause := [[(-1,[36, 578]), (1,[368, 57]), (-1,[68, 357]), (-1,[38, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 6 7 3 4 1 8
def clause : Clause := [[(1,[134, 678]), (-1,[148, 367]), (-1,[138, 467]), (-1,[348, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(1,[25]), (-1,[56]), (-1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(-1,[235]), (-1,[256]), (1,[236]), (1,[356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [[(-1,[257]), (-1,[278]), (1,[258]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (1,[279]), (-1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(1,[356]), (-1,[367]), (-1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [[(-1,[567]), (-1,[578]), (1,[568]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C52

namespace C53
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,5,0)]), (-1,[(5,6,7)]), (-1,[(0,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C53

namespace C54
def terms : SignedPoly := [((-10137/20000),[]), (1,[(1,2,4)]), (1,[(2,6,7)]), (1,[(4,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C54

namespace C55
def terms : SignedPoly := [((-10137/20000),[]), (1,[(9,2,4)]), (1,[(2,6,7)]), (1,[(4,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C55

namespace C56
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [[(1,[27]), (-1,[26]), (-1,[267]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (2,5,8) 7
def clause : Clause := [[(1,[258]), (-1,[257]), (-1,[578]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [[(1,[456]), (-1,[457]), (-1,[567]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (5,6,8) 7
def clause : Clause := [[(1,[568]), (-1,[567]), (-1,[678]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨0,3,4,1,8⟩
def clause : Clause := [[(1,[34, 18]), (-1,[13, 48]), (-1,[38, 14])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨2,4,1,6,9⟩
def clause : Clause := [[(-1,[124, 269]), (-1,[246, 129]), (1,[249, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [[(-1,[34, 458]), (-1,[45, 348]), (1,[48, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨4,2,1,6,7⟩
def clause : Clause := [[(-1,[124, 467]), (-1,[246, 147]), (1,[247, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨4,2,1,7,9⟩
def clause : Clause := [[(1,[124, 479]), (-1,[247, 149]), (-1,[249, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨5,0,3,6,7⟩
def clause : Clause := [[(-1,[35, 567]), (-1,[56, 357]), (1,[57, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨5,3,4,6,7⟩
def clause : Clause := [[(-1,[345, 567]), (1,[356, 457]), (-1,[357, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨5,3,6,7,8⟩
def clause : Clause := [[(1,[356, 578]), (-1,[357, 568]), (-1,[358, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨6,0,3,4,1⟩
def clause : Clause := [[(-1,[36, 146]), (-1,[46, 136]), (1,[16, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 0 7 3 4 5 8
def clause : Clause := [[(1,[345, 78]), (-1,[458, 37]), (-1,[358, 47]), (-1,[348, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 0 7 3 4 1 8
def clause : Clause := [[(1,[134, 78]), (-1,[148, 37]), (-1,[138, 47]), (-1,[348, 17])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 2 5 3 1 6 9
def clause : Clause := [[(-1,[136, 259]), (-1,[169, 235]), (1,[369, 125]), (-1,[139, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 2 6 0 3 7 8
def clause : Clause := [[(1,[37, 268]), (-1,[378, 26]), (-1,[78, 236]), (-1,[38, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 4 7 0 3 1 8
def clause : Clause := [[(-1,[13, 478]), (-1,[138, 47]), (1,[18, 347]), (-1,[38, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 6 8 0 3 4 1
def clause : Clause := [[(1,[34, 168]), (-1,[134, 68]), (-1,[14, 368]), (-1,[13, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.affine (3,1,7,8)
def clause : Clause := [[(1,[137]), (1,[378]), (-1,[138]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.affine (4,5,6,7)
def clause : Clause := [[(1,[456]), (-1,[467]), (-1,[457]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.supportPent (3,8,4,7,0) true
def clause : Clause := [(rel.index facts true).getD []]
end C89

namespace C90
def rel : Relation := Relation.supportPent (0,7,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C90

namespace C91
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C91

namespace C92
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.plucker ⟨2,3,5,6,9⟩
def clause : Clause := [[(-1,[235, 269]), (1,[236, 259]), (-1,[239, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.plucker ⟨1,5,6,8,9⟩
def clause : Clause := [[(1,[156, 189]), (-1,[158, 169]), (-1,[159, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.plucker ⟨6,0,3,4,9⟩
def clause : Clause := [[(-1,[36, 469]), (-1,[46, 369]), (1,[69, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.plucker ⟨7,0,3,4,8⟩
def clause : Clause := [[(-1,[37, 478]), (-1,[47, 378]), (1,[78, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.plucker ⟨7,3,4,5,6⟩
def clause : Clause := [[(-1,[347, 567]), (-1,[357, 467]), (1,[367, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.plucker ⟨7,3,5,6,8⟩
def clause : Clause := [[(-1,[357, 678]), (1,[367, 578]), (-1,[378, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.plucker ⟨8,0,3,4,7⟩
def clause : Clause := [[(-1,[38, 478]), (1,[48, 378]), (-1,[78, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.six 2 5 0 3 4 6
def clause : Clause := [[(-1,[34, 256]), (1,[346, 25]), (-1,[46, 235]), (-1,[36, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.six 3 5 2 4 6 7
def clause : Clause := [[(-1,[246, 357]), (-1,[467, 235]), (-1,[267, 345]), (1,[247, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.six 1 6 0 3 4 8
def clause : Clause := [[(1,[34, 168]), (-1,[348, 16]), (-1,[48, 136]), (-1,[38, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.six 7 9 0 2 4 1
def clause : Clause := [[(-1,[24, 179]), (1,[124, 79]), (-1,[14, 279]), (-1,[12, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C110

namespace C111
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.plucker ⟨0,3,4,8,9⟩
def clause : Clause := [[(1,[34, 89]), (-1,[38, 49]), (-1,[39, 48])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.plucker ⟨1,4,5,6,9⟩
def clause : Clause := [[(-1,[145, 169]), (-1,[146, 159]), (1,[149, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.plucker ⟨6,0,3,4,5⟩
def clause : Clause := [[(-1,[36, 456]), (-1,[46, 356]), (1,[56, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.plucker ⟨6,0,3,5,8⟩
def clause : Clause := [[(-1,[36, 568]), (1,[56, 368]), (-1,[68, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.six 2 6 0 3 4 7
def clause : Clause := [[(-1,[34, 267]), (-1,[347, 26]), (-1,[47, 236]), (1,[37, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.six 4 7 5 1 6 9
def clause : Clause := [[(1,[156, 479]), (-1,[169, 457]), (-1,[569, 147]), (-1,[159, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.six 1 7 0 3 4 8
def clause : Clause := [[(-1,[34, 178]), (-1,[348, 17]), (1,[48, 137]), (-1,[38, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(-1,[14]), (1,[16]), (-1,[46]), (1,[146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.plucker ⟨3,0,5,1,8⟩
def clause : Clause := [[(1,[35, 138]), (-1,[13, 358]), (-1,[38, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.plucker ⟨1,3,7,8,9⟩
def clause : Clause := [[(1,[137, 189]), (-1,[138, 179]), (-1,[139, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.plucker ⟨6,0,2,4,7⟩
def clause : Clause := [[(-1,[26, 467]), (-1,[46, 267]), (1,[67, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.plucker ⟨6,2,4,1,9⟩
def clause : Clause := [[(-1,[246, 169]), (1,[126, 469]), (-1,[269, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.plucker ⟨7,0,2,3,5⟩
def clause : Clause := [[(-1,[27, 357]), (-1,[37, 257]), (1,[57, 237])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.six 0 8 2 3 5 6
def clause : Clause := [[(-1,[235, 68]), (1,[356, 28]), (-1,[256, 38]), (-1,[236, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.six 0 8 2 5 1 6
def clause : Clause := [[(-1,[125, 68]), (1,[156, 28]), (-1,[126, 58]), (-1,[256, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.affine (0,3,4,7)
def clause : Clause := [[(-1,[34]), (-1,[47]), (1,[37]), (1,[347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.affine (0,5,1,6)
def clause : Clause := [[(-1,[15]), (1,[16]), (-1,[56]), (1,[156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C132

namespace C133
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C133

namespace C134
def rel : Relation := Relation.plucker ⟨0,3,6,7,8⟩
def clause : Clause := [[(-1,[36, 78]), (-1,[37, 68]), (1,[38, 67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C134

namespace C135
def rel : Relation := Relation.plucker ⟨7,2,3,4,6⟩
def clause : Clause := [[(-1,[237, 467]), (1,[247, 367]), (-1,[267, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C135

namespace C136
def rel : Relation := Relation.plucker ⟨7,2,4,1,9⟩
def clause : Clause := [[(-1,[247, 179]), (1,[127, 479]), (-1,[279, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C136

namespace C137
def rel : Relation := Relation.plucker ⟨8,0,3,4,1⟩
def clause : Clause := [[(-1,[38, 148]), (1,[48, 138]), (-1,[18, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C137

namespace C138
def rel : Relation := Relation.six 0 6 3 4 5 8
def clause : Clause := [[(-1,[345, 68]), (-1,[458, 36]), (1,[358, 46]), (-1,[348, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C138

namespace C139
def rel : Relation := Relation.six 2 6 0 4 7 8
def clause : Clause := [[(-1,[47, 268]), (-1,[478, 26]), (1,[78, 246]), (-1,[48, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C139

namespace C140
def rel : Relation := Relation.six 2 7 3 1 6 9
def clause : Clause := [[(-1,[136, 279]), (-1,[169, 237]), (1,[369, 127]), (-1,[139, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C140

namespace C141
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [[(1,[25]), (-1,[26]), (-1,[256]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C141

namespace C142
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(-1,[25, 357]), (-1,[35, 257]), (1,[57, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C142

namespace C143
def rel : Relation := Relation.plucker ⟨7,0,3,1,8⟩
def clause : Clause := [[(-1,[37, 178]), (-1,[17, 378]), (1,[78, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C143

namespace C144
def rel : Relation := Relation.plucker ⟨7,2,3,1,8⟩
def clause : Clause := [[(-1,[237, 178]), (-1,[127, 378]), (1,[278, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C144

namespace C145
def rel : Relation := Relation.six 2 7 0 3 6 8
def clause : Clause := [[(-1,[36, 278]), (1,[368, 27]), (-1,[68, 237]), (-1,[38, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C145

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause, C137.clause, C138.clause, C139.clause, C140.clause, C141.clause, C142.clause, C143.clause, C144.clause, C145.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C53.terms (by
      have hS := p.triangle_spread (i := 2) (j := 5) (k := 0) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 5) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 5) (c := 0) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 5)|+|sarea (W 6) (W 7) (W 0)| ≤ sarea (W 3) (W 5) (W 0) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 5) := Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 0) := Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C53.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 5) (W 6) (W 7),sarea_cycle (W 0) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C54.terms (by
      have hS := p.triangle_spread (i := 7) (j := 1) (k := 4) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 1) (b := 2) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 2) (c := 4) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 2)|+|sarea (W 6) (W 7) (W 4)| ≤ sarea (W 1) (W 2) (W 4) at hS
      have hb : sarea (W 6) (W 7) (W 2) < 0 := Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C54.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 2) (W 6) (W 7),sarea_cycle (W 4) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C55.terms (by
      have hS := p.triangle_spread (i := 6) (j := 1) (k := 4) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 9) (b := 2) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 2) (c := 4) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 2)|+|sarea (W 6) (W 7) (W 4)| ≤ sarea (W 9) (W 2) (W 4) at hS
      have hb : sarea (W 6) (W 7) (W 2) < 0 := Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C55.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 2) (W 6) (W 7),sarea_cycle (W 4) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,8,4,7,0) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,7,4,8,3) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C91.terms (by
      have h := p.upper_area.2
      norm_num [C91.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel false (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel false (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel false (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel true (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel false (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel false (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel true (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel true (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel true (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel false (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel true (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel false (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel true (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel true (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel false (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel false (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel false (by decide) (by decide +kernel)),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel true (by decide) (by decide +kernel)),
    (by rw [← C134.index_eq]; exact equation_clause hs C134.rel true (by decide) (by decide +kernel)),
    (by rw [← C135.index_eq]; exact equation_clause hs C135.rel true (by decide) (by decide +kernel)),
    (by rw [← C136.index_eq]; exact equation_clause hs C136.rel true (by decide) (by decide +kernel)),
    (by rw [← C137.index_eq]; exact equation_clause hs C137.rel false (by decide) (by decide +kernel)),
    (by rw [← C138.index_eq]; exact equation_clause hs C138.rel false (by decide) (by decide +kernel)),
    (by rw [← C139.index_eq]; exact equation_clause hs C139.rel true (by decide) (by decide +kernel)),
    (by rw [← C140.index_eq]; exact equation_clause hs C140.rel false (by decide) (by decide +kernel)),
    (by rw [← C141.index_eq]; exact equation_clause hs C141.rel true (by decide) (by decide +kernel)),
    (by rw [← C142.index_eq]; exact equation_clause hs C142.rel true (by decide) (by decide +kernel)),
    (by rw [← C143.index_eq]; exact equation_clause hs C143.rel false (by decide) (by decide +kernel)),
    (by rw [← C144.index_eq]; exact equation_clause hs C144.rel false (by decide) (by decide +kernel)),
    (by rw [← C145.index_eq]; exact equation_clause hs C145.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [22, 86, 71], ⟨268, false, (221437/1000000)⟩⟩, ⟨.polynomial 1, [81, 72, 48], ⟨38, true, (38189/125000)⟩⟩, ⟨.polynomial 1, [19, 82, 73], ⟨368, false, (285929/1000000)⟩⟩, ⟨.polynomial 2, [81, 78, 44], ⟨14, true, (334703/1000000)⟩⟩, ⟨.polynomial 3, [71, 66, 54], ⟨235, true, (297423/1000000)⟩⟩, ⟨.polynomial 4, [68, 65, 40], ⟨125, true, (468631/1000000)⟩⟩, ⟨.polynomial 5, [66, 64, 36], ⟨127, true, (35143/125000)⟩⟩, ⟨.polynomial 6, [64, 63, 35], ⟨289, true, (418383/1000000)⟩⟩]
def state0 : List Endpoint := [⟨289, true, (418383/1000000)⟩, ⟨127, true, (35143/125000)⟩, ⟨125, true, (468631/1000000)⟩, ⟨235, true, (297423/1000000)⟩, ⟨14, true, (334703/1000000)⟩, ⟨368, false, (285929/1000000)⟩, ⟨38, true, (38189/125000)⟩, ⟨268, false, (221437/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [90, 79, 88, 84, 25], ⟨56, true, (28819/125000)⟩⟩, ⟨.polynomial 8, [90, 80, 89, 83, 26], ⟨16, true, (27629/250000)⟩⟩, ⟨.polynomial 9, [76, 66, 74, 73, 17], ⟨246, true, (135477/1000000)⟩⟩, ⟨.polynomial 10, [74, 3, 72, 67, 10], ⟨259, true, (150439/500000)⟩⟩, ⟨.polynomial 11, [94, 64, 10, 66, 33], ⟨358, true, (44921/250000)⟩⟩, ⟨.polynomial 12, [92, 0, 11, 63, 33], ⟨378, true, (49587/500000)⟩⟩, ⟨.polynomial 13, [83, 54, 79, 66, 18], ⟨248, true, (125513/1000000)⟩⟩, ⟨.polynomial 14, [102, 54, 88, 80, 30], ⟨129, true, (102359/1000000)⟩⟩]
def state1 : List Endpoint := [⟨129, true, (102359/1000000)⟩, ⟨248, true, (125513/1000000)⟩, ⟨378, true, (49587/500000)⟩, ⟨358, true, (44921/250000)⟩, ⟨259, true, (150439/500000)⟩, ⟨246, true, (135477/1000000)⟩, ⟨16, true, (27629/250000)⟩, ⟨56, true, (28819/125000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [97, 49, 89, 67, 30], ⟨139, true, (149093/1000000)⟩⟩, ⟨.polynomial 16, [15, 60, 93, 69, 19], ⟨48, true, (51417/250000)⟩⟩, ⟨.polynomial 17, [82, 51, 2, 60, 25], ⟨149, true, (55441/500000)⟩⟩, ⟨.polynomial 18, [14, 97, 69, 107, 81, 102, 35], ⟨237, true, (35473/200000)⟩⟩, ⟨.polynomial 19, [73, 91, 60, 100, 72, 10, 21], ⟨46, true, (151249/1000000)⟩⟩, ⟨.polynomial 20, [61, 106, 80, 99, 6, 96, 31], ⟨78, true, (81621/500000)⟩⟩, ⟨.polynomial 21, [90, 0, 80, 20, 2, 93, 44], ⟨367, true, (3687/25000)⟩⟩, ⟨.polynomial 22, [86, 93, 79, 99, 11, 94, 45], ⟨569, true, (66241/250000)⟩⟩]
def state2 : List Endpoint := [⟨569, true, (66241/250000)⟩, ⟨367, true, (3687/25000)⟩, ⟨78, true, (81621/500000)⟩, ⟨46, true, (151249/1000000)⟩, ⟨237, true, (35473/200000)⟩, ⟨149, true, (55441/500000)⟩, ⟨48, true, (51417/250000)⟩, ⟨139, true, (149093/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [84, 2, 82, 98, 17, 95, 46], ⟨167, true, (518/3125)⟩⟩, ⟨.polynomial 24, [83, 95, 80, 96, 81, 3, 47], ⟨679, true, (94297/500000)⟩⟩, ⟨.polynomial 25, [106, 87, 97, 21, 24, 89, 51], ⟨368, true, (37397/250000)⟩⟩, ⟨.polynomial 25, [107, 88, 98, 22, 25, 90, 24], ⟨25, true, (3663/12500)⟩⟩, ⟨.polynomial 26, [24, 90, 69, 0, 106, 22, 39], ⟨17, true, (37641/200000)⟩⟩, ⟨.polynomial 27, [16, 115, 105, 97, 27, 92, 49], ⟨268, true, (112013/1000000)⟩⟩, ⟨.polynomial 28, [59, 98, 16, 90, 78, 88, 29], ⟨137, true, (57497/250000)⟩⟩, ⟨.polynomial 29, [119, 81, 109, 26, 116, 85, 51], ⟨247, true, (68903/500000)⟩⟩]
def state3 : List Endpoint := [⟨247, true, (68903/500000)⟩, ⟨137, true, (57497/250000)⟩, ⟨268, true, (112013/1000000)⟩, ⟨17, true, (37641/200000)⟩, ⟨25, true, (3663/12500)⟩, ⟨368, true, (37397/250000)⟩, ⟨679, true, (94297/500000)⟩, ⟨167, true, (518/3125)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 30, [117, 19, 10, 27, 116, 82, 52], ⟨278, true, (156181/1000000)⟩⟩, ⟨.polynomial 31, [115, 70, 20, 111, 31, 77, 46], ⟨347, true, (75403/500000)⟩⟩, ⟨.polynomial 32, [114, 65, 105, 84, 32, 66, 31], ⟨57, true, (159867/1000000)⟩⟩, ⟨.polynomial 33, [75, 12, 83, 73, 87, 10, 39], ⟨678, true, (54691/500000)⟩⟩, ⟨.polynomial 34, [122, 15, 25], ⟨24, true, (189863/500000)⟩⟩, ⟨.polynomial 35, [123, 28, 100], ⟨25, true, (52069/125000)⟩⟩, ⟨.polynomial 36, [124, 109, 8], ⟨28, true, (298013/1000000)⟩⟩, ⟨.polynomial 37, [59, 119, 30], ⟨356, false, (474437/1000000)⟩⟩]
def state4 : List Endpoint := [⟨356, false, (474437/1000000)⟩, ⟨28, true, (298013/1000000)⟩, ⟨25, true, (52069/125000)⟩, ⟨24, true, (189863/500000)⟩, ⟨678, true, (54691/500000)⟩, ⟨57, true, (159867/1000000)⟩, ⟨347, true, (75403/500000)⟩, ⟨278, true, (156181/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 38, [120, 30, 89], ⟨13, true, (74129/250000)⟩⟩, ⟨.polynomial 39, [121, 113, 18], ⟨37, true, (8337/25000)⟩⟩, ⟨.polynomial 40, [122, 113, 15], ⟨38, true, (83897/250000)⟩⟩, ⟨.polynomial 41, [121, 14, 84], ⟨14, true, (74841/200000)⟩⟩, ⟨.polynomial 42, [56, 107, 4], ⟨235, false, (294517/500000)⟩⟩, ⟨.polynomial 43, [25, 107, 95], ⟨235, true, (72673/200000)⟩⟩, ⟨.polynomial 44, [14, 108, 90], ⟨245, true, (161903/500000)⟩⟩, ⟨.polynomial 45, [110, 103, 23], ⟨259, true, (112741/250000)⟩⟩]
def state5 : List Endpoint := [⟨259, true, (112741/250000)⟩, ⟨245, true, (161903/500000)⟩, ⟨235, true, (72673/200000)⟩, ⟨235, false, (294517/500000)⟩, ⟨14, true, (74841/200000)⟩, ⟨38, true, (83897/250000)⟩, ⟨37, true, (8337/25000)⟩, ⟨13, true, (74129/250000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨259, true, (112741/250000)⟩, ⟨245, true, (161903/500000)⟩, ⟨235, true, (72673/200000)⟩, ⟨235, false, (294517/500000)⟩, ⟨14, true, (74841/200000)⟩, ⟨38, true, (83897/250000)⟩, ⟨37, true, (8337/25000)⟩, ⟨13, true, (74129/250000)⟩, ⟨28, true, (298013/1000000)⟩, ⟨25, true, (52069/125000)⟩, ⟨24, true, (189863/500000)⟩, ⟨678, true, (54691/500000)⟩, ⟨57, true, (159867/1000000)⟩, ⟨347, true, (75403/500000)⟩, ⟨278, true, (156181/1000000)⟩, ⟨137, true, (57497/250000)⟩, ⟨268, true, (112013/1000000)⟩, ⟨17, true, (37641/200000)⟩, ⟨679, true, (94297/500000)⟩, ⟨167, true, (518/3125)⟩, ⟨569, true, (66241/250000)⟩, ⟨367, true, (3687/25000)⟩, ⟨46, true, (151249/1000000)⟩, ⟨237, true, (35473/200000)⟩, ⟨149, true, (55441/500000)⟩, ⟨48, true, (51417/250000)⟩, ⟨139, true, (149093/1000000)⟩, ⟨129, true, (102359/1000000)⟩, ⟨248, true, (125513/1000000)⟩, ⟨358, true, (44921/250000)⟩, ⟨246, true, (135477/1000000)⟩, ⟨56, true, (28819/125000)⟩, ⟨125, true, (468631/1000000)⟩, ⟨368, false, (285929/1000000)⟩, ⟨268, false, (221437/1000000)⟩, ⟨158, false, (59570624709/100000000000)⟩, ⟨138, false, (156946695733/250000000000)⟩, ⟨358, false, (353360686973/1000000000000)⟩, ⟨135, false, (797989/1000000)⟩, ⟨134, false, (102413738979/125000000000)⟩, ⟨345, false, (362297446023/1000000000000)⟩, ⟨127, false, (23758634633/40000000000)⟩, ⟨259, false, (333963/500000)⟩, ⟨125, false, (748974110301/1000000000000)⟩, ⟨249, false, (431799553443/500000000000)⟩, ⟨124, false, (212735644081/250000000000)⟩, ⟨245, false, (270881688951/500000000000)⟩, ⟨58, false, (36359621853/50000000000)⟩, ⟨15, false, (285296229291/500000000000)⟩, ⟨14, false, (357519/500000)⟩, ⟨45, false, (6842700747/12500000000)⟩, ⟨38, false, (471928964157/1000000000000)⟩, ⟨36, false, (209457295739/1000000000000)⟩, ⟨13, false, (285296229291/500000000000)⟩, ⟨35, false, (797989/1000000)⟩, ⟨34, false, (702667483507/1000000000000)⟩, ⟨28, false, (50929526051/125000000000)⟩, ⟨27, false, (208951984563/500000000000)⟩, ⟨26, false, (18359426233/125000000000)⟩, ⟨25, false, (280064836299/500000000000)⟩, ⟨24, false, (67014073101/125000000000)⟩, ⟨23, false, (12974759847/62500000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (350582717691/1000000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨145, true, (44684593233/250000000000)⟩, ⟨138, true, (355437469777/1000000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (635750838741/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (63148122121/100000000000)⟩, ⟨345, true, (202011/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨236, true, (93/1000)⟩, ⟨89, true, (47999699501/125000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (19037686593/40000000000)⟩, ⟨15, true, (192874731337/1000000000000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (2922406011/6250000000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 22, 23, 24, 25, 27, 28, 29, 30, 31, 32, 33, 35, 37, 39, 42, 45, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 79, 80, 81, 82, 84, 86, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 104, 106, 108, 110, 111, 112, 113, 116, 118, 119, 121, 124, 125, 126, 128, 130, 131, 133, 134, 135, 137] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.polynomial 46, [86, 14, 63], ⟨258, true, (342181/1000000)⟩⟩, ⟨.polynomial 47, [86, 85, 20], ⟨127, true, (4397/12500)⟩⟩, ⟨.polynomial 48, [86, 85, 20], ⟨279, true, (187297/500000)⟩⟩, ⟨.polynomial 49, [81, 24, 67], ⟨356, true, (8337/25000)⟩⟩, ⟨.polynomial 50, [72, 71, 22], ⟨469, true, (187297/500000)⟩⟩, ⟨.polynomial 51, [69, 68, 16], ⟨568, true, (147691/500000)⟩⟩, ⟨.polynomial 52, [8, 52], ⟨234, true, (170933/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,7, true⟩, [67, 37, 29, 108, 107, 103], ⟨67, true, (23711/250000)⟩⟩]
def state6 : List Endpoint := [⟨67, true, (23711/250000)⟩, ⟨234, true, (170933/1000000)⟩, ⟨568, true, (147691/500000)⟩, ⟨469, true, (187297/500000)⟩, ⟨356, true, (8337/25000)⟩, ⟨279, true, (187297/500000)⟩, ⟨127, true, (4397/12500)⟩, ⟨258, true, (342181/1000000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,2,7), 6, 0,4, false⟩, [65, 92, 0, 109, 68, 104], ⟨46, false, (55361/200000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,4, false⟩, [66, 93, 1, 110, 108, 2, 22], ⟨346, true, (225869/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [66, 26, 102, 111, 14, 99, 79], ⟨146, true, (3999/10000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [67, 27, 103, 112, 28, 9, 73], ⟨167, true, (178237/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 0,1, true⟩, [67, 2, 34, 109, 19, 16], ⟨16, true, (14169/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,8, false⟩, [67, 9, 44, 110, 18, 42], ⟨368, true, (161183/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [68, 10, 45, 111, 107, 40, 79], ⟨169, true, (54603/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [69, 93, 27, 21, 40, 95, 87], ⟨478, true, (10613/100000)⟩⟩]
def state7 : List Endpoint := [⟨478, true, (10613/100000)⟩, ⟨169, true, (54603/500000)⟩, ⟨368, true, (161183/1000000)⟩, ⟨16, true, (14169/125000)⟩, ⟨167, true, (178237/1000000)⟩, ⟨146, true, (3999/10000)⟩, ⟨346, true, (225869/1000000)⟩, ⟨46, false, (55361/200000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [69, 93, 3, 113, 41, 96, 85], ⟨468, true, (141679/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,4, true⟩, [68, 3, 109, 114, 72, 97], ⟨346, false, (407401/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [69, 4, 110, 115, 72, 47], ⟨356, false, (448071/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [70, 5, 111, 116, 115, 32, 3], ⟨467, true, (53489/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [71, 6, 112, 117, 115, 99, 86], ⟨156, true, (311227/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,8, false⟩, [72, 7, 113, 118, 68, 58], ⟨568, false, (510221/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,8, false⟩, [72, 95, 34, 118, 30, 50, 21], ⟨278, true, (47907/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [73, 96, 35, 119, 115, 6, 17], ⟨678, true, (70799/500000)⟩⟩]
def state8 : List Endpoint := [⟨678, true, (70799/500000)⟩, ⟨278, true, (47907/250000)⟩, ⟨568, false, (510221/1000000)⟩, ⟨156, true, (311227/1000000)⟩, ⟨467, true, (53489/500000)⟩, ⟨356, false, (448071/1000000)⟩, ⟨346, false, (407401/1000000)⟩, ⟨468, true, (141679/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [73, 94, 41, 120, 34, 113], ⟨247, true, (34913/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [74, 95, 42, 121, 30, 105, 101], ⟨378, true, (31737/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,1, false⟩, [29, 104, 112, 49, 58, 105], ⟨157, true, (87183/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [72, 97, 25, 2, 115, 51], ⟨479, true, (23511/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [72, 23, 111, 58, 130, 32, 121], ⟨16, true, (61641/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [73, 1, 26, 4, 131, 33, 122], ⟨17, true, (8599/40000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [72, 50, 113, 117, 31, 118], ⟨246, true, (35429/250000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,1, true⟩, [73, 51, 114, 118, 76, 106, 55], ⟨146, false, (143413/250000)⟩⟩]
def state9 : List Endpoint := [⟨146, false, (143413/250000)⟩, ⟨246, true, (35429/250000)⟩, ⟨17, true, (8599/40000)⟩, ⟨16, true, (61641/500000)⟩, ⟨479, true, (23511/250000)⟩, ⟨157, true, (87183/500000)⟩, ⟨378, true, (31737/200000)⟩, ⟨247, true, (34913/250000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨146, false, (143413/250000)⟩, ⟨246, true, (35429/250000)⟩, ⟨17, true, (8599/40000)⟩, ⟨16, true, (61641/500000)⟩, ⟨157, true, (87183/500000)⟩, ⟨378, true, (31737/200000)⟩, ⟨678, true, (70799/500000)⟩, ⟨278, true, (47907/250000)⟩, ⟨568, false, (510221/1000000)⟩, ⟨156, true, (311227/1000000)⟩, ⟨467, true, (53489/500000)⟩, ⟨356, false, (448071/1000000)⟩, ⟨346, false, (407401/1000000)⟩, ⟨468, true, (141679/1000000)⟩, ⟨169, true, (54603/500000)⟩, ⟨368, true, (161183/1000000)⟩, ⟨167, true, (178237/1000000)⟩, ⟨146, true, (3999/10000)⟩, ⟨46, false, (55361/200000)⟩, ⟨234, true, (170933/1000000)⟩, ⟨568, true, (147691/500000)⟩, ⟨279, true, (187297/500000)⟩, ⟨259, true, (112741/250000)⟩, ⟨235, true, (72673/200000)⟩, ⟨38, true, (83897/250000)⟩, ⟨13, true, (74129/250000)⟩, ⟨28, true, (298013/1000000)⟩, ⟨25, true, (52069/125000)⟩, ⟨347, true, (75403/500000)⟩, ⟨137, true, (57497/250000)⟩, ⟨569, true, (66241/250000)⟩, ⟨367, true, (3687/25000)⟩, ⟨46, true, (151249/1000000)⟩, ⟨149, true, (55441/500000)⟩, ⟨48, true, (51417/250000)⟩, ⟨129, true, (102359/1000000)⟩, ⟨358, true, (44921/250000)⟩, ⟨56, true, (28819/125000)⟩, ⟨368, false, (285929/1000000)⟩, ⟨268, false, (221437/1000000)⟩, ⟨158, false, (59570624709/100000000000)⟩, ⟨138, false, (156946695733/250000000000)⟩, ⟨358, false, (353360686973/1000000000000)⟩, ⟨135, false, (797989/1000000)⟩, ⟨134, false, (102413738979/125000000000)⟩, ⟨345, false, (362297446023/1000000000000)⟩, ⟨127, false, (23758634633/40000000000)⟩, ⟨259, false, (333963/500000)⟩, ⟨125, false, (748974110301/1000000000000)⟩, ⟨249, false, (431799553443/500000000000)⟩, ⟨124, false, (212735644081/250000000000)⟩, ⟨245, false, (270881688951/500000000000)⟩, ⟨58, false, (36359621853/50000000000)⟩, ⟨15, false, (285296229291/500000000000)⟩, ⟨14, false, (357519/500000)⟩, ⟨45, false, (6842700747/12500000000)⟩, ⟨38, false, (471928964157/1000000000000)⟩, ⟨36, false, (209457295739/1000000000000)⟩, ⟨13, false, (285296229291/500000000000)⟩, ⟨35, false, (797989/1000000)⟩, ⟨34, false, (702667483507/1000000000000)⟩, ⟨28, false, (50929526051/125000000000)⟩, ⟨26, false, (18359426233/125000000000)⟩, ⟨25, false, (280064836299/500000000000)⟩, ⟨23, false, (12974759847/62500000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨145, true, (44684593233/250000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (635750838741/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (63148122121/100000000000)⟩, ⟨345, true, (202011/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨236, true, (93/1000)⟩, ⟨89, true, (47999699501/125000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (19037686593/40000000000)⟩, ⟨15, true, (192874731337/1000000000000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 20, 21, 23, 25, 26, 29, 32, 34, 37, 39, 40, 41, 45, 47, 52, 53, 54, 56, 57, 59, 61, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 93, 94, 96, 97, 101, 102, 103, 104, 106, 107, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 133, 134, 135] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(2,5,9), 6, 4,9, true⟩, [47, 30, 80, 84, 49, 70], ⟨469, false, (610161/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 5,1, true⟩, [48, 31, 81, 85, 49, 68], ⟨156, false, (16483/31250)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [48, 18, 83, 84, 21, 80, 30], ⟨346, true, (232107/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [46, 7, 32, 78, 80, 74, 71], ⟨478, true, (28669/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,3, true⟩, [15, 70, 35, 79, 63, 61], ⟨37, false, (7972/15625)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [16, 71, 36, 80, 99, 42], ⟨57, true, (23987/125000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [17, 72, 37, 81, 30, 58, 94], ⟨78, false, (33637/100000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,1, false⟩, [18, 73, 38, 82, 50, 81], ⟨137, false, (447431/1000000)⟩⟩]
def state10 : List Endpoint := [⟨137, false, (447431/1000000)⟩, ⟨78, false, (33637/100000)⟩, ⟨57, true, (23987/125000)⟩, ⟨37, false, (7972/15625)⟩, ⟨478, true, (28669/250000)⟩, ⟨346, true, (232107/1000000)⟩, ⟨156, false, (16483/31250)⟩, ⟨469, false, (610161/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 3,8, true⟩, [19, 74, 39, 83, 50, 46], ⟨378, false, (266023/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,5, false⟩, [20, 75, 40, 84, 88, 81], ⟨457, true, (24959/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [21, 76, 41, 85, 86, 19], ⟨157, true, (196551/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,8, true⟩, [22, 77, 42, 86, 47, 31], ⟨578, true, (49301/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [12, 28, 22, 81, 97, 13], ⟨247, true, (38099/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [53, 78, 1, 2, 107, 38, 37], ⟨37, true, (371461/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [54, 79, 2, 3, 51, 17, 102], ⟨67, true, (59743/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 3,4, true⟩, [23, 21, 3, 81, 60, 27, 92], ⟨347, false, (151837/500000)⟩⟩]
def state11 : List Endpoint := [⟨347, false, (151837/500000)⟩, ⟨67, true, (59743/500000)⟩, ⟨37, true, (371461/1000000)⟩, ⟨247, true, (38099/250000)⟩, ⟨578, true, (49301/500000)⟩, ⟨157, true, (196551/1000000)⟩, ⟨457, true, (24959/250000)⟩, ⟨378, false, (266023/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 53, [1, 82], ⟨35, true, (89917/125000)⟩⟩, ⟨.polynomial 54, [98, 27], ⟨124, true, (176707/250000)⟩⟩, ⟨.polynomial 55, [99, 28], ⟨249, true, (176707/250000)⟩⟩, ⟨.polynomial 56, [114, 51, 20], ⟨24, true, (77193/200000)⟩⟩, ⟨.polynomial 57, [115, 5, 101], ⟨27, true, (152743/500000)⟩⟩, ⟨.polynomial 58, [114, 53, 18], ⟨34, true, (119089/250000)⟩⟩, ⟨.polynomial 59, [115, 25, 96], ⟨13, true, (154641/500000)⟩⟩, ⟨.polynomial 1, [116, 111, 38], ⟨38, true, (347183/1000000)⟩⟩]
def state12 : List Endpoint := [⟨38, true, (347183/1000000)⟩, ⟨13, true, (154641/500000)⟩, ⟨34, true, (119089/250000)⟩, ⟨27, true, (152743/500000)⟩, ⟨24, true, (77193/200000)⟩, ⟨249, true, (176707/250000)⟩, ⟨124, true, (176707/250000)⟩, ⟨35, true, (89917/125000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 60, [116, 18, 14], ⟨45, true, (96183/250000)⟩⟩, ⟨.polynomial 2, [117, 27, 94], ⟨14, true, (16039/40000)⟩⟩, ⟨.polynomial 61, [13, 109, 16], ⟨245, true, (21577/62500)⟩⟩, ⟨.polynomial 4, [111, 109, 36], ⟨125, true, (497227/1000000)⟩⟩, ⟨.polynomial 62, [111, 35, 16], ⟨258, true, (38323/100000)⟩⟩, ⟨.polynomial 5, [111, 110, 45], ⟨127, true, (364237/1000000)⟩⟩, ⟨.polynomial 63, [20, 40, 96], ⟨456, true, (149907/500000)⟩⟩, ⟨.polynomial 64, [100, 27, 96], ⟨148, true, (75169/250000)⟩⟩]
def state13 : List Endpoint := [⟨148, true, (75169/250000)⟩, ⟨456, true, (149907/500000)⟩, ⟨127, true, (364237/1000000)⟩, ⟨258, true, (38323/100000)⟩, ⟨125, true, (497227/1000000)⟩, ⟨245, true, (21577/62500)⟩, ⟨14, true, (16039/40000)⟩, ⟨45, true, (96183/250000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 65, [98, 20, 38], ⟨568, true, (833/2500)⟩⟩, ⟨.polynomial 66, [10, 67, 9, 7, 93], ⟨18, true, (72161/250000)⟩⟩, ⟨.polynomial 7, [17, 122, 127, 124, 90], ⟨56, true, (47109/200000)⟩⟩, ⟨.polynomial 9, [8, 115, 16, 119, 82], ⟨246, true, (29297/200000)⟩⟩, ⟨.polynomial 67, [18, 116, 0, 71, 85], ⟨126, true, (93479/1000000)⟩⟩, ⟨.polynomial 11, [20, 114, 13, 116, 97], ⟨358, true, (97509/500000)⟩⟩, ⟨.polynomial 68, [16, 109, 13, 115, 83], ⟨48, true, (221037/1000000)⟩⟩, ⟨.polynomial 13, [58, 7, 21, 116, 83], ⟨248, true, (71481/500000)⟩⟩]
def state14 : List Endpoint := [⟨248, true, (71481/500000)⟩, ⟨48, true, (221037/1000000)⟩, ⟨358, true, (97509/500000)⟩, ⟨126, true, (93479/1000000)⟩, ⟨246, true, (29297/200000)⟩, ⟨56, true, (47109/200000)⟩, ⟨18, true, (72161/250000)⟩, ⟨568, true, (833/2500)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨248, true, (71481/500000)⟩, ⟨48, true, (221037/1000000)⟩, ⟨358, true, (97509/500000)⟩, ⟨126, true, (93479/1000000)⟩, ⟨246, true, (29297/200000)⟩, ⟨56, true, (47109/200000)⟩, ⟨18, true, (72161/250000)⟩, ⟨568, true, (833/2500)⟩, ⟨148, true, (75169/250000)⟩, ⟨456, true, (149907/500000)⟩, ⟨127, true, (364237/1000000)⟩, ⟨258, true, (38323/100000)⟩, ⟨125, true, (497227/1000000)⟩, ⟨14, true, (16039/40000)⟩, ⟨38, true, (347183/1000000)⟩, ⟨13, true, (154641/500000)⟩, ⟨34, true, (119089/250000)⟩, ⟨27, true, (152743/500000)⟩, ⟨24, true, (77193/200000)⟩, ⟨249, true, (176707/250000)⟩, ⟨124, true, (176707/250000)⟩, ⟨35, true, (89917/125000)⟩, ⟨347, false, (151837/500000)⟩, ⟨67, true, (59743/500000)⟩, ⟨37, true, (371461/1000000)⟩, ⟨157, true, (196551/1000000)⟩, ⟨378, false, (266023/1000000)⟩, ⟨137, false, (447431/1000000)⟩, ⟨78, false, (33637/100000)⟩, ⟨37, false, (7972/15625)⟩, ⟨478, true, (28669/250000)⟩, ⟨156, false, (16483/31250)⟩, ⟨469, false, (610161/1000000)⟩, ⟨146, false, (143413/250000)⟩, ⟨17, true, (8599/40000)⟩, ⟨378, true, (31737/200000)⟩, ⟨678, true, (70799/500000)⟩, ⟨568, false, (510221/1000000)⟩, ⟨467, true, (53489/500000)⟩, ⟨356, false, (448071/1000000)⟩, ⟨346, false, (407401/1000000)⟩, ⟨468, true, (141679/1000000)⟩, ⟨169, true, (54603/500000)⟩, ⟨146, true, (3999/10000)⟩, ⟨46, false, (55361/200000)⟩, ⟨279, true, (187297/500000)⟩, ⟨259, true, (112741/250000)⟩, ⟨235, true, (72673/200000)⟩, ⟨28, true, (298013/1000000)⟩, ⟨25, true, (52069/125000)⟩, ⟨46, true, (151249/1000000)⟩, ⟨149, true, (55441/500000)⟩, ⟨368, false, (285929/1000000)⟩, ⟨268, false, (221437/1000000)⟩, ⟨158, false, (59570624709/100000000000)⟩, ⟨138, false, (156946695733/250000000000)⟩, ⟨358, false, (353360686973/1000000000000)⟩, ⟨134, false, (102413738979/125000000000)⟩, ⟨345, false, (362297446023/1000000000000)⟩, ⟨259, false, (333963/500000)⟩, ⟨125, false, (748974110301/1000000000000)⟩, ⟨249, false, (431799553443/500000000000)⟩, ⟨124, false, (212735644081/250000000000)⟩, ⟨245, false, (270881688951/500000000000)⟩, ⟨58, false, (36359621853/50000000000)⟩, ⟨15, false, (285296229291/500000000000)⟩, ⟨14, false, (357519/500000)⟩, ⟨45, false, (6842700747/12500000000)⟩, ⟨38, false, (471928964157/1000000000000)⟩, ⟨13, false, (285296229291/500000000000)⟩, ⟨35, false, (797989/1000000)⟩, ⟨34, false, (702667483507/1000000000000)⟩, ⟨28, false, (50929526051/125000000000)⟩, ⟨26, false, (18359426233/125000000000)⟩, ⟨25, false, (280064836299/500000000000)⟩, ⟨23, false, (12974759847/62500000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (44684593233/250000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (635750838741/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (63148122121/100000000000)⟩, ⟨345, true, (202011/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨89, true, (47999699501/125000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (19037686593/40000000000)⟩, ⟨15, true, (192874731337/1000000000000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 29, 31, 32, 33, 35, 36, 38, 39, 40, 42, 45, 46, 48, 50, 51, 52, 53, 54, 57, 58, 61, 62, 63, 66, 67, 72, 73, 78, 79, 80, 81, 82, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 113, 114, 115, 116, 117, 118, 119, 120, 121, 123, 124, 126, 127, 128, 129, 130, 131, 132, 133, 135, 136, 137] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.polynomial 69, [20, 38, 4, 79, 33], ⟨247, true, (155561/1000000)⟩⟩, ⟨.polynomial 70, [0, 52, 20, 80, 63], ⟨479, true, (97519/1000000)⟩⟩, ⟨.polynomial 71, [23, 79, 7, 86, 41], ⟨57, true, (198191/1000000)⟩⟩, ⟨.polynomial 72, [91, 80, 87, 12, 42], ⟨457, true, (26039/250000)⟩⟩, ⟨.polynomial 73, [88, 11, 6, 81, 43], ⟨578, true, (21927/200000)⟩⟩, ⟨.polynomial 14, [107, 56, 101, 25, 71], ⟨129, true, (106353/1000000)⟩⟩, ⟨.polynomial 15, [21, 84, 102, 91, 71], ⟨139, true, (154029/1000000)⟩⟩, ⟨.polynomial 74, [107, 50, 57, 90, 47], ⟨16, true, (62907/500000)⟩⟩]
def state15 : List Endpoint := [⟨16, true, (62907/500000)⟩, ⟨139, true, (154029/1000000)⟩, ⟨129, true, (106353/1000000)⟩, ⟨578, true, (21927/200000)⟩, ⟨457, true, (26039/250000)⟩, ⟨57, true, (198191/1000000)⟩, ⟨479, true, (97519/1000000)⟩, ⟨247, true, (155561/1000000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 17, [27, 86, 2, 88, 67], ⟨149, true, (14153/125000)⟩⟩, ⟨.polynomial 18, [56, 108, 93, 27, 100, 25, 76], ⟨237, true, (20823/100000)⟩⟩, ⟨.polynomial 19, [97, 105, 18, 110, 96, 2, 54], ⟨138, true, (355453/1000000)⟩⟩, ⟨.polynomial 19, [98, 106, 19, 111, 97, 3, 66], ⟨46, true, (156727/1000000)⟩⟩, ⟨.polynomial 75, [93, 36, 14, 111, 98, 9, 40], ⟨345, true, (26427/125000)⟩⟩, ⟨.polynomial 76, [21, 37, 2, 112, 99, 47, 70], ⟨78, true, (20107/100000)⟩⟩, ⟨.polynomial 21, [107, 0, 104, 28, 4, 109, 86], ⟨367, true, (2698/15625)⟩⟩, ⟨.polynomial 22, [107, 109, 104, 112, 61, 110, 87], ⟨569, true, (149611/500000)⟩⟩]
def state16 : List Endpoint := [⟨569, true, (149611/500000)⟩, ⟨367, true, (2698/15625)⟩, ⟨78, true, (20107/100000)⟩, ⟨345, true, (26427/125000)⟩, ⟨46, true, (156727/1000000)⟩, ⟨138, true, (355453/1000000)⟩, ⟨237, true, (20823/100000)⟩, ⟨149, true, (14153/125000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 23, [19, 2, 106, 22, 26, 111, 88], ⟨167, true, (48789/250000)⟩⟩, ⟨.polynomial 24, [107, 111, 62, 112, 106, 3, 89], ⟨679, true, (219049/1000000)⟩⟩, ⟨.polynomial 25, [118, 29, 113, 65, 32, 110, 92], ⟨368, true, (181603/1000000)⟩⟩, ⟨.polynomial 26, [32, 110, 98, 68, 118, 31, 82], ⟨17, true, (56423/250000)⟩⟩, ⟨.polynomial 77, [103, 66, 62, 67, 13, 112, 80], ⟨369, true, (128103/1000000)⟩⟩, ⟨.polynomial 78, [56, 122, 7, 114, 35, 111, 50], ⟨268, true, (128859/1000000)⟩⟩, ⟨.polynomial 28, [98, 115, 57, 25, 11, 112, 75], ⟨137, true, (255331/1000000)⟩⟩, ⟨.polynomial 29, [41, 107, 122, 70, 40, 10, 93], ⟨247, true, (168263/1000000)⟩⟩]
def state17 : List Endpoint := [⟨247, true, (168263/1000000)⟩, ⟨137, true, (255331/1000000)⟩, ⟨268, true, (128859/1000000)⟩, ⟨369, true, (128103/1000000)⟩, ⟨17, true, (56423/250000)⟩, ⟨368, true, (181603/1000000)⟩, ⟨679, true, (219049/1000000)⟩, ⟨167, true, (48789/250000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 30, [41, 26, 10, 71, 72, 108, 94], ⟨278, true, (40189/200000)⟩⟩, ⟨.polynomial 31, [46, 55, 27, 124, 39, 21, 89], ⟨347, true, (23513/125000)⟩⟩, ⟨.polynomial 79, [41, 56, 15, 125, 40, 105, 48], ⟨18, true, (13279/40000)⟩⟩, ⟨.polynomial 80, [114, 122, 40, 8, 42, 68, 98], ⟨168, true, (24957/100000)⟩⟩, ⟨.polynomial 36, [129, 123, 6], ⟨28, true, (314859/1000000)⟩⟩, ⟨.polynomial 81, [99, 26, 113], ⟨37, false, (253399/500000)⟩⟩, ⟨.polynomial 38, [130, 22, 113], ⟨13, true, (155907/500000)⟩⟩, ⟨.polynomial 39, [131, 54, 16], ⟨37, true, (192579/500000)⟩⟩]
def state18 : List Endpoint := [⟨37, true, (192579/500000)⟩, ⟨13, true, (155907/500000)⟩, ⟨37, false, (253399/500000)⟩, ⟨28, true, (314859/1000000)⟩, ⟨168, true, (24957/100000)⟩, ⟨18, true, (13279/40000)⟩, ⟨347, true, (23513/125000)⟩, ⟨278, true, (40189/200000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨37, true, (192579/500000)⟩, ⟨13, true, (155907/500000)⟩, ⟨37, false, (253399/500000)⟩, ⟨28, true, (314859/1000000)⟩, ⟨168, true, (24957/100000)⟩, ⟨18, true, (13279/40000)⟩, ⟨347, true, (23513/125000)⟩, ⟨278, true, (40189/200000)⟩, ⟨247, true, (168263/1000000)⟩, ⟨137, true, (255331/1000000)⟩, ⟨268, true, (128859/1000000)⟩, ⟨369, true, (128103/1000000)⟩, ⟨17, true, (56423/250000)⟩, ⟨368, true, (181603/1000000)⟩, ⟨679, true, (219049/1000000)⟩, ⟨167, true, (48789/250000)⟩, ⟨569, true, (149611/500000)⟩, ⟨367, true, (2698/15625)⟩, ⟨78, true, (20107/100000)⟩, ⟨345, true, (26427/125000)⟩, ⟨46, true, (156727/1000000)⟩, ⟨237, true, (20823/100000)⟩, ⟨149, true, (14153/125000)⟩, ⟨139, true, (154029/1000000)⟩, ⟨129, true, (106353/1000000)⟩, ⟨578, true, (21927/200000)⟩, ⟨457, true, (26039/250000)⟩, ⟨57, true, (198191/1000000)⟩, ⟨479, true, (97519/1000000)⟩, ⟨248, true, (71481/500000)⟩, ⟨48, true, (221037/1000000)⟩, ⟨358, true, (97509/500000)⟩, ⟨126, true, (93479/1000000)⟩, ⟨246, true, (29297/200000)⟩, ⟨56, true, (47109/200000)⟩, ⟨148, true, (75169/250000)⟩, ⟨249, true, (176707/250000)⟩, ⟨124, true, (176707/250000)⟩, ⟨35, true, (89917/125000)⟩, ⟨157, true, (196551/1000000)⟩, ⟨378, false, (266023/1000000)⟩, ⟨137, false, (447431/1000000)⟩, ⟨478, true, (28669/250000)⟩, ⟨156, false, (16483/31250)⟩, ⟨469, false, (610161/1000000)⟩, ⟨678, true, (70799/500000)⟩, ⟨568, false, (510221/1000000)⟩, ⟨467, true, (53489/500000)⟩, ⟨346, false, (407401/1000000)⟩, ⟨368, false, (285929/1000000)⟩, ⟨268, false, (221437/1000000)⟩, ⟨158, false, (59570624709/100000000000)⟩, ⟨358, false, (353360686973/1000000000000)⟩, ⟨134, false, (102413738979/125000000000)⟩, ⟨345, false, (362297446023/1000000000000)⟩, ⟨259, false, (333963/500000)⟩, ⟨125, false, (748974110301/1000000000000)⟩, ⟨249, false, (431799553443/500000000000)⟩, ⟨124, false, (212735644081/250000000000)⟩, ⟨245, false, (270881688951/500000000000)⟩, ⟨58, false, (36359621853/50000000000)⟩, ⟨15, false, (285296229291/500000000000)⟩, ⟨14, false, (357519/500000)⟩, ⟨45, false, (6842700747/12500000000)⟩, ⟨38, false, (471928964157/1000000000000)⟩, ⟨13, false, (285296229291/500000000000)⟩, ⟨35, false, (797989/1000000)⟩, ⟨34, false, (702667483507/1000000000000)⟩, ⟨28, false, (50929526051/125000000000)⟩, ⟨26, false, (18359426233/125000000000)⟩, ⟨25, false, (280064836299/500000000000)⟩, ⟨23, false, (12974759847/62500000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (44684593233/250000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (635750838741/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (63148122121/100000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨89, true, (47999699501/125000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨15, true, (192874731337/1000000000000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 25, 26, 27, 28, 29, 30, 32, 33, 34, 35, 36, 37, 40, 51, 52, 53, 57, 58, 59, 62, 63, 64, 68, 69, 70, 72, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 121, 122, 123, 124, 125, 126, 127, 128, 130, 131, 132, 133, 134, 135] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 40, [94, 90, 13], ⟨38, true, (367603/1000000)⟩⟩, ⟨.polynomial 82, [94, 28, 27], ⟨45, true, (395347/1000000)⟩⟩, ⟨.polynomial 41, [95, 14, 77], ⟨14, true, (102923/250000)⟩⟩, ⟨.polynomial 83, [30, 21, 28], ⟨58, true, (15903/31250)⟩⟩, ⟨.polynomial 43, [25, 90, 84], ⟨235, true, (39423/100000)⟩⟩, ⟨.polynomial 84, [93, 89, 16], ⟨239, true, (314103/1000000)⟩⟩, ⟨.polynomial 44, [14, 92, 32], ⟨245, true, (365419/1000000)⟩⟩, ⟨.polynomial 85, [65, 15, 82], ⟨127, false, (7371/12500)⟩⟩]
def state19 : List Endpoint := [⟨127, false, (7371/12500)⟩, ⟨245, true, (365419/1000000)⟩, ⟨239, true, (314103/1000000)⟩, ⟨235, true, (39423/100000)⟩, ⟨58, true, (15903/31250)⟩, ⟨14, true, (102923/250000)⟩, ⟨45, true, (395347/1000000)⟩, ⟨38, true, (367603/1000000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 45, [95, 92, 24], ⟨259, true, (242611/500000)⟩⟩, ⟨.polynomial 46, [95, 16, 34], ⟨258, true, (20179/50000)⟩⟩, ⟨.polynomial 47, [42, 95, 25], ⟨127, true, (76327/200000)⟩⟩, ⟨.polynomial 48, [96, 95, 25], ⟨279, true, (405049/1000000)⟩⟩, ⟨.polynomial 49, [92, 29, 85], ⟨356, true, (22417/62500)⟩⟩, ⟨.polynomial 86, [54, 53, 85], ⟨138, false, (310227/500000)⟩⟩, ⟨.polynomial 87, [40, 61, 87], ⟨456, true, (152067/500000)⟩⟩, ⟨.polynomial 50, [62, 43, 29], ⟨469, true, (211773/500000)⟩⟩]
def state20 : List Endpoint := [⟨469, true, (211773/500000)⟩, ⟨456, true, (152067/500000)⟩, ⟨138, false, (310227/500000)⟩, ⟨356, true, (22417/62500)⟩, ⟨279, true, (405049/1000000)⟩, ⟨127, true, (76327/200000)⟩, ⟨258, true, (20179/50000)⟩, ⟨259, true, (242611/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 88, [55, 41, 88], ⟨158, true, (199593/500000)⟩⟩, ⟨.polynomial 51, [90, 42, 62], ⟨568, true, (344233/1000000)⟩⟩, ⟨.polynomial 89, [17, 20], ⟨378, true, (185491/1000000)⟩⟩, ⟨.polynomial 90, [19, 83], ⟨78, true, (207477/1000000)⟩⟩, ⟨.polynomial 52, [15, 79], ⟨234, true, (46363/250000)⟩⟩, ⟨.polynomial 91, [40], ⟨135, false, (98573/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [90, 32, 112, 117, 19, 59, 57], ⟨146, true, (428493/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [91, 33, 113, 118, 35, 12, 95], ⟨167, true, (200849/1000000)⟩⟩]
def state21 : List Endpoint := [⟨167, true, (200849/1000000)⟩, ⟨146, true, (428493/1000000)⟩, ⟨135, false, (98573/125000)⟩, ⟨234, true, (46363/250000)⟩, ⟨78, true, (207477/1000000)⟩, ⟨378, true, (185491/1000000)⟩, ⟨568, true, (344233/1000000)⟩, ⟨158, true, (199593/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 0,4, false⟩, [90, 11, 58, 118, 91, 22], ⟨46, false, (129437/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,8, false⟩, [91, 12, 59, 119, 24, 56], ⟨368, true, (93977/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [92, 13, 60, 120, 56, 108, 103], ⟨468, true, (37637/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [93, 14, 61, 121, 118, 50, 101], ⟨169, true, (55507/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [92, 2, 118, 122, 66, 24], ⟨56, true, (242039/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [93, 3, 119, 123, 95, 60], ⟨356, false, (445049/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [94, 4, 120, 124, 123, 36, 72], ⟨467, true, (116013/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [95, 5, 121, 125, 123, 112, 14], ⟨156, true, (64161/200000)⟩⟩]
def state22 : List Endpoint := [⟨156, true, (64161/200000)⟩, ⟨467, true, (116013/1000000)⟩, ⟨356, false, (445049/1000000)⟩, ⟨56, true, (242039/1000000)⟩, ⟨169, true, (55507/500000)⟩, ⟨468, true, (37637/250000)⟩, ⟨368, true, (93977/500000)⟩, ⟨46, false, (129437/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 2,8, false⟩, [95, 58, 59, 125, 35, 61, 22], ⟨278, true, (27493/125000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [96, 59, 60, 126, 123, 6, 15], ⟨678, true, (39129/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [92, 109, 23, 42, 70, 56], ⟨479, true, (49819/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [92, 19, 119, 68, 131, 32, 126], ⟨16, true, (127319/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [93, 20, 120, 69, 73, 60], ⟨126, true, (94157/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [94, 2, 25, 45, 133, 34, 128], ⟨17, true, (121237/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,3, false⟩, [93, 54, 122, 125, 33, 32], ⟨236, true, (49313/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [94, 55, 123, 126, 32, 75], ⟨246, true, (9331/62500)⟩⟩]
def state23 : List Endpoint := [⟨246, true, (9331/62500)⟩, ⟨236, true, (49313/500000)⟩, ⟨17, true, (121237/500000)⟩, ⟨126, true, (94157/1000000)⟩, ⟨16, true, (127319/1000000)⟩, ⟨479, true, (49819/500000)⟩, ⟨678, true, (39129/250000)⟩, ⟨278, true, (27493/125000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨246, true, (9331/62500)⟩, ⟨236, true, (49313/500000)⟩, ⟨17, true, (121237/500000)⟩, ⟨126, true, (94157/1000000)⟩, ⟨16, true, (127319/1000000)⟩, ⟨479, true, (49819/500000)⟩, ⟨678, true, (39129/250000)⟩, ⟨278, true, (27493/125000)⟩, ⟨156, true, (64161/200000)⟩, ⟨467, true, (116013/1000000)⟩, ⟨356, false, (445049/1000000)⟩, ⟨56, true, (242039/1000000)⟩, ⟨169, true, (55507/500000)⟩, ⟨368, true, (93977/500000)⟩, ⟨46, false, (129437/500000)⟩, ⟨167, true, (200849/1000000)⟩, ⟨146, true, (428493/1000000)⟩, ⟨135, false, (98573/125000)⟩, ⟨234, true, (46363/250000)⟩, ⟨78, true, (207477/1000000)⟩, ⟨378, true, (185491/1000000)⟩, ⟨568, true, (344233/1000000)⟩, ⟨456, true, (152067/500000)⟩, ⟨138, false, (310227/500000)⟩, ⟨279, true, (405049/1000000)⟩, ⟨259, true, (242611/500000)⟩, ⟨127, false, (7371/12500)⟩, ⟨235, true, (39423/100000)⟩, ⟨38, true, (367603/1000000)⟩, ⟨13, true, (155907/500000)⟩, ⟨168, true, (24957/100000)⟩, ⟨18, true, (13279/40000)⟩, ⟨347, true, (23513/125000)⟩, ⟨247, true, (168263/1000000)⟩, ⟨137, true, (255331/1000000)⟩, ⟨369, true, (128103/1000000)⟩, ⟨679, true, (219049/1000000)⟩, ⟨569, true, (149611/500000)⟩, ⟨367, true, (2698/15625)⟩, ⟨345, true, (26427/125000)⟩, ⟨46, true, (156727/1000000)⟩, ⟨149, true, (14153/125000)⟩, ⟨139, true, (154029/1000000)⟩, ⟨129, true, (106353/1000000)⟩, ⟨358, true, (97509/500000)⟩, ⟨148, true, (75169/250000)⟩, ⟨35, true, (89917/125000)⟩, ⟨157, true, (196551/1000000)⟩, ⟨156, false, (16483/31250)⟩, ⟨469, false, (610161/1000000)⟩, ⟨568, false, (510221/1000000)⟩, ⟨346, false, (407401/1000000)⟩, ⟨368, false, (285929/1000000)⟩, ⟨268, false, (221437/1000000)⟩, ⟨158, false, (59570624709/100000000000)⟩, ⟨358, false, (353360686973/1000000000000)⟩, ⟨134, false, (102413738979/125000000000)⟩, ⟨345, false, (362297446023/1000000000000)⟩, ⟨259, false, (333963/500000)⟩, ⟨125, false, (748974110301/1000000000000)⟩, ⟨249, false, (431799553443/500000000000)⟩, ⟨124, false, (212735644081/250000000000)⟩, ⟨245, false, (270881688951/500000000000)⟩, ⟨58, false, (36359621853/50000000000)⟩, ⟨15, false, (285296229291/500000000000)⟩, ⟨14, false, (357519/500000)⟩, ⟨45, false, (6842700747/12500000000)⟩, ⟨38, false, (471928964157/1000000000000)⟩, ⟨13, false, (285296229291/500000000000)⟩, ⟨35, false, (797989/1000000)⟩, ⟨34, false, (702667483507/1000000000000)⟩, ⟨28, false, (50929526051/125000000000)⟩, ⟨26, false, (18359426233/125000000000)⟩, ⟨25, false, (280064836299/500000000000)⟩, ⟨23, false, (12974759847/62500000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (44684593233/250000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (635750838741/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (63148122121/100000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨89, true, (47999699501/125000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 25, 26, 28, 31, 32, 35, 39, 41, 44, 45, 46, 48, 49, 51, 54, 56, 57, 59, 60, 62, 63, 64, 71, 75, 78, 79, 83, 84, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 129, 130, 131, 133, 134, 135, 136, 137] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(2,5,9), 6, 4,1, true⟩, [58, 37, 87, 90, 61, 81, 41], ⟨146, false, (286663/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [27, 16, 89, 4, 19, 87, 33], ⟨346, true, (256219/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [19, 49, 36, 85, 87, 82, 47], ⟨478, true, (117491/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,2, true⟩, [13, 79, 41, 86, 77, 76, 75], ⟨27, false, (400107/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [14, 80, 42, 87, 50, 15], ⟨57, true, (100447/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [15, 81, 43, 88, 33, 68, 97], ⟨78, false, (163513/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,1, false⟩, [16, 82, 44, 89, 23, 88], ⟨137, false, (439577/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,6, false⟩, [17, 83, 45, 90, 17], ⟨367, false, (259049/1000000)⟩⟩]
def state24 : List Endpoint := [⟨367, false, (259049/1000000)⟩, ⟨137, false, (439577/1000000)⟩, ⟨78, false, (163513/500000)⟩, ⟨57, true, (100447/500000)⟩, ⟨27, false, (400107/1000000)⟩, ⟨478, true, (117491/1000000)⟩, ⟨346, true, (256219/1000000)⟩, ⟨146, false, (286663/500000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 3,8, true⟩, [18, 84, 46, 91, 63, 60], ⟨378, false, (26543/100000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,5, false⟩, [19, 85, 47, 92, 48, 31], ⟨457, true, (26933/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [20, 86, 48, 93, 94, 18], ⟨157, true, (199887/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,8, true⟩, [21, 87, 49, 94, 55, 32], ⟨578, true, (28171/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 1,9, true⟩, [22, 88, 50, 95, 54, 89, 24], ⟨179, true, (109517/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [67, 88, 1, 2, 59, 42, 41], ⟨37, true, (197077/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [68, 89, 2, 3, 25, 18, 106], ⟨67, true, (122759/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 3,4, true⟩, [65, 21, 3, 91, 72, 66, 100], ⟨347, false, (60471/200000)⟩⟩]
def state25 : List Endpoint := [⟨347, false, (60471/200000)⟩, ⟨67, true, (122759/1000000)⟩, ⟨37, true, (197077/500000)⟩, ⟨179, true, (109517/1000000)⟩, ⟨578, true, (28171/250000)⟩, ⟨157, true, (199887/1000000)⟩, ⟨457, true, (26933/250000)⟩, ⟨378, false, (26543/100000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 53, [1, 92], ⟨35, true, (722609/1000000)⟩⟩, ⟨.polynomial 54, [105, 26], ⟨124, true, (715863/1000000)⟩⟩, ⟨.polynomial 55, [106, 27], ⟨249, true, (715863/1000000)⟩⟩, ⟨.polynomial 56, [115, 59, 19], ⟨24, true, (399023/1000000)⟩⟩, ⟨.polynomial 58, [115, 60, 18], ⟨34, true, (252973/500000)⟩⟩, ⟨.polynomial 92, [90, 16, 104], ⟨37, false, (100819/200000)⟩⟩, ⟨.polynomial 59, [117, 26, 104], ⟨13, true, (313319/1000000)⟩⟩, ⟨.polynomial 1, [118, 115, 36], ⟨38, true, (186977/500000)⟩⟩]
def state26 : List Endpoint := [⟨38, true, (186977/500000)⟩, ⟨13, true, (313319/1000000)⟩, ⟨37, false, (100819/200000)⟩, ⟨34, true, (252973/500000)⟩, ⟨24, true, (399023/1000000)⟩, ⟨249, true, (715863/1000000)⟩, ⟨124, true, (715863/1000000)⟩, ⟨35, true, (722609/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 2, [118, 26, 102], ⟨14, true, (214237/500000)⟩⟩, ⟨.polynomial 93, [20, 44, 13], ⟨58, true, (104211/200000)⟩⟩, ⟨.polynomial 94, [27, 113, 61], ⟨239, true, (319729/1000000)⟩⟩, ⟨.polynomial 61, [60, 116, 17], ⟨245, true, (73799/200000)⟩⟩, ⟨.polynomial 62, [117, 35, 16], ⟨258, true, (106407/250000)⟩⟩, ⟨.polynomial 5, [32, 117, 44], ⟨127, true, (194003/500000)⟩⟩, ⟨.polynomial 64, [108, 27, 105], ⟨148, true, (303491/1000000)⟩⟩, ⟨.polynomial 95, [40, 36, 67], ⟨469, true, (4347/10000)⟩⟩]
def state27 : List Endpoint := [⟨469, true, (4347/10000)⟩, ⟨148, true, (303491/1000000)⟩, ⟨127, true, (194003/500000)⟩, ⟨258, true, (106407/250000)⟩, ⟨245, true, (73799/200000)⟩, ⟨239, true, (319729/1000000)⟩, ⟨58, true, (104211/200000)⟩, ⟨14, true, (214237/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨469, true, (4347/10000)⟩, ⟨148, true, (303491/1000000)⟩, ⟨127, true, (194003/500000)⟩, ⟨258, true, (106407/250000)⟩, ⟨245, true, (73799/200000)⟩, ⟨239, true, (319729/1000000)⟩, ⟨58, true, (104211/200000)⟩, ⟨14, true, (214237/500000)⟩, ⟨38, true, (186977/500000)⟩, ⟨13, true, (313319/1000000)⟩, ⟨37, false, (100819/200000)⟩, ⟨34, true, (252973/500000)⟩, ⟨24, true, (399023/1000000)⟩, ⟨249, true, (715863/1000000)⟩, ⟨124, true, (715863/1000000)⟩, ⟨35, true, (722609/1000000)⟩, ⟨347, false, (60471/200000)⟩, ⟨67, true, (122759/1000000)⟩, ⟨37, true, (197077/500000)⟩, ⟨179, true, (109517/1000000)⟩, ⟨578, true, (28171/250000)⟩, ⟨157, true, (199887/1000000)⟩, ⟨378, false, (26543/100000)⟩, ⟨367, false, (259049/1000000)⟩, ⟨137, false, (439577/1000000)⟩, ⟨78, false, (163513/500000)⟩, ⟨27, false, (400107/1000000)⟩, ⟨478, true, (117491/1000000)⟩, ⟨146, false, (286663/500000)⟩, ⟨17, true, (121237/500000)⟩, ⟨678, true, (39129/250000)⟩, ⟨467, true, (116013/1000000)⟩, ⟨356, false, (445049/1000000)⟩, ⟨169, true, (55507/500000)⟩, ⟨46, false, (129437/500000)⟩, ⟨146, true, (428493/1000000)⟩, ⟨378, true, (185491/1000000)⟩, ⟨138, false, (310227/500000)⟩, ⟨279, true, (405049/1000000)⟩, ⟨259, true, (242611/500000)⟩, ⟨235, true, (39423/100000)⟩, ⟨168, true, (24957/100000)⟩, ⟨18, true, (13279/40000)⟩, ⟨369, true, (128103/1000000)⟩, ⟨345, true, (26427/125000)⟩, ⟨46, true, (156727/1000000)⟩, ⟨149, true, (14153/125000)⟩, ⟨129, true, (106353/1000000)⟩, ⟨156, false, (16483/31250)⟩, ⟨469, false, (610161/1000000)⟩, ⟨346, false, (407401/1000000)⟩, ⟨368, false, (285929/1000000)⟩, ⟨268, false, (221437/1000000)⟩, ⟨158, false, (59570624709/100000000000)⟩, ⟨358, false, (353360686973/1000000000000)⟩, ⟨134, false, (102413738979/125000000000)⟩, ⟨345, false, (362297446023/1000000000000)⟩, ⟨259, false, (333963/500000)⟩, ⟨125, false, (748974110301/1000000000000)⟩, ⟨249, false, (431799553443/500000000000)⟩, ⟨124, false, (212735644081/250000000000)⟩, ⟨245, false, (270881688951/500000000000)⟩, ⟨58, false, (36359621853/50000000000)⟩, ⟨15, false, (285296229291/500000000000)⟩, ⟨14, false, (357519/500000)⟩, ⟨45, false, (6842700747/12500000000)⟩, ⟨38, false, (471928964157/1000000000000)⟩, ⟨13, false, (285296229291/500000000000)⟩, ⟨35, false, (797989/1000000)⟩, ⟨34, false, (702667483507/1000000000000)⟩, ⟨28, false, (50929526051/125000000000)⟩, ⟨25, false, (280064836299/500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (44684593233/250000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (635750838741/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (63148122121/100000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨89, true, (47999699501/125000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 28, 29, 31, 34, 38, 41, 42, 44, 46, 48, 52, 55, 56, 57, 59, 62, 63, 67, 71, 72, 73, 75, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 96, [21, 20, 72], ⟨158, true, (405571/1000000)⟩⟩, ⟨.polynomial 7, [16, 90, 93, 7, 67], ⟨56, true, (6127/25000)⟩⟩, ⟨.polynomial 97, [42, 86, 7, 89, 59], ⟨236, true, (99409/1000000)⟩⟩, ⟨.polynomial 9, [7, 87, 16, 90, 60], ⟨246, true, (37763/250000)⟩⟩, ⟨.polynomial 67, [18, 88, 0, 51, 63], ⟨126, true, (23923/250000)⟩⟩, ⟨.polynomial 11, [20, 87, 13, 49, 74], ⟨358, true, (208153/1000000)⟩⟩, ⟨.polynomial 69, [20, 37, 2, 81, 34], ⟨247, true, (169357/1000000)⟩⟩, ⟨.polynomial 70, [0, 53, 20, 82, 67], ⟨479, true, (100771/1000000)⟩⟩]
def state28 : List Endpoint := [⟨479, true, (100771/1000000)⟩, ⟨247, true, (169357/1000000)⟩, ⟨358, true, (208153/1000000)⟩, ⟨126, true, (23923/250000)⟩, ⟨246, true, (37763/250000)⟩, ⟨236, true, (99409/1000000)⟩, ⟨56, true, (6127/25000)⟩, ⟨158, true, (405571/1000000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 71, [23, 81, 6, 88, 40], ⟨57, true, (202213/1000000)⟩⟩, ⟨.polynomial 14, [103, 55, 99, 23, 73], ⟨129, true, (107833/1000000)⟩⟩, ⟨.polynomial 15, [19, 84, 100, 91, 73], ⟨139, true, (154687/1000000)⟩⟩, ⟨.polynomial 98, [10, 44, 85, 52, 59], ⟨189, true, (32341/250000)⟩⟩, ⟨.polynomial 74, [104, 47, 57, 91, 62], ⟨16, true, (133591/1000000)⟩⟩, ⟨.polynomial 99, [105, 13, 58, 56, 63], ⟨69, true, (4641/31250)⟩⟩, ⟨.polynomial 100, [32, 41, 105, 50, 30], ⟨78, true, (210217/1000000)⟩⟩, ⟨.polynomial 100, [33, 42, 106, 51, 40], ⟨347, true, (97179/500000)⟩⟩]
def state29 : List Endpoint := [⟨347, true, (97179/500000)⟩, ⟨78, true, (210217/1000000)⟩, ⟨69, true, (4641/31250)⟩, ⟨16, true, (133591/1000000)⟩, ⟨189, true, (32341/250000)⟩, ⟨139, true, (154687/1000000)⟩, ⟨129, true, (107833/1000000)⟩, ⟨57, true, (202213/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 101, [0, 89, 96, 47, 39], ⟨457, true, (1741/15625)⟩⟩, ⟨.polynomial 102, [97, 47, 53, 90, 40], ⟨578, true, (61391/500000)⟩⟩, ⟨.polynomial 103, [26, 45, 3, 100, 40], ⟨48, true, (239183/1000000)⟩⟩, ⟨.polynomial 17, [32, 93, 9, 95, 76], ⟨149, true, (1792/15625)⟩⟩, ⟨.polynomial 18, [60, 111, 100, 32, 106, 31, 85], ⟨237, true, (220719/1000000)⟩⟩, ⟨.polynomial 19, [104, 110, 22, 113, 103, 8, 55], ⟨138, true, (383879/1000000)⟩⟩, ⟨.polynomial 19, [105, 111, 23, 114, 104, 9, 59], ⟨46, true, (160167/1000000)⟩⟩, ⟨.polynomial 75, [100, 41, 17, 114, 105, 14, 48], ⟨345, true, (22879/100000)⟩⟩]
def state30 : List Endpoint := [⟨345, true, (22879/100000)⟩, ⟨46, true, (160167/1000000)⟩, ⟨138, true, (383879/1000000)⟩, ⟨237, true, (220719/1000000)⟩, ⟨149, true, (1792/15625)⟩, ⟨48, true, (239183/1000000)⟩, ⟨578, true, (61391/500000)⟩, ⟨457, true, (1741/15625)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 76, [25, 42, 2, 115, 106, 53, 79], ⟨78, true, (217101/1000000)⟩⟩, ⟨.polynomial 21, [22, 0, 110, 33, 4, 114, 95], ⟨367, true, (188707/1000000)⟩⟩, ⟨.polynomial 22, [113, 114, 110, 32, 65, 115, 96], ⟨569, true, (317339/1000000)⟩⟩, ⟨.polynomial 23, [22, 2, 112, 69, 29, 116, 97], ⟨167, true, (215329/1000000)⟩⟩, ⟨.polynomial 24, [113, 116, 66, 117, 112, 3, 98], ⟨679, true, (229659/1000000)⟩⟩, ⟨.polynomial 104, [40, 116, 6, 69, 121, 33, 100], ⟨346, true, (257997/1000000)⟩⟩, ⟨.polynomial 25, [122, 33, 119, 70, 38, 117, 101], ⟨368, true, (49553/250000)⟩⟩, ⟨.polynomial 77, [110, 70, 64, 71, 20, 118, 89], ⟨369, true, (13789/100000)⟩⟩]
def state31 : List Endpoint := [⟨369, true, (13789/100000)⟩, ⟨368, true, (49553/250000)⟩, ⟨346, true, (257997/1000000)⟩, ⟨679, true, (229659/1000000)⟩, ⟨167, true, (215329/1000000)⟩, ⟨569, true, (317339/1000000)⟩, ⟨367, true, (188707/1000000)⟩, ⟨78, true, (217101/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 78, [68, 125, 7, 29, 40, 117, 42], ⟨268, true, (18253/125000)⟩⟩, ⟨.polynomial 28, [105, 30, 69, 28, 11, 118, 85], ⟨137, true, (283131/1000000)⟩⟩, ⟨.polynomial 105, [30, 114, 65, 74, 119, 10, 66], ⟨247, true, (182139/1000000)⟩⟩, ⟨.polynomial 31, [50, 62, 29, 126, 43, 18, 97], ⟨347, true, (20067/100000)⟩⟩, ⟨.polynomial 79, [45, 63, 14, 127, 44, 111, 52], ⟨18, true, (354849/1000000)⟩⟩, ⟨.polynomial 106, [119, 24, 18, 116, 45, 72, 106], ⟨168, true, (138689/500000)⟩⟩, ⟨.polynomial 107, [50, 57, 45, 76, 132, 30, 98], ⟨79, true, (266321/1000000)⟩⟩, ⟨.polynomial 108, [131, 16, 9], ⟨34, true, (127791/250000)⟩⟩]
def state32 : List Endpoint := [⟨34, true, (127791/250000)⟩, ⟨79, true, (266321/1000000)⟩, ⟨168, true, (138689/500000)⟩, ⟨18, true, (354849/1000000)⟩, ⟨347, true, (20067/100000)⟩, ⟨247, true, (182139/1000000)⟩, ⟨137, true, (283131/1000000)⟩, ⟨268, true, (18253/125000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨34, true, (127791/250000)⟩, ⟨79, true, (266321/1000000)⟩, ⟨168, true, (138689/500000)⟩, ⟨18, true, (354849/1000000)⟩, ⟨347, true, (20067/100000)⟩, ⟨247, true, (182139/1000000)⟩, ⟨137, true, (283131/1000000)⟩, ⟨268, true, (18253/125000)⟩, ⟨369, true, (13789/100000)⟩, ⟨368, true, (49553/250000)⟩, ⟨679, true, (229659/1000000)⟩, ⟨167, true, (215329/1000000)⟩, ⟨569, true, (317339/1000000)⟩, ⟨367, true, (188707/1000000)⟩, ⟨78, true, (217101/1000000)⟩, ⟨345, true, (22879/100000)⟩, ⟨46, true, (160167/1000000)⟩, ⟨237, true, (220719/1000000)⟩, ⟨149, true, (1792/15625)⟩, ⟨48, true, (239183/1000000)⟩, ⟨578, true, (61391/500000)⟩, ⟨457, true, (1741/15625)⟩, ⟨69, true, (4641/31250)⟩, ⟨16, true, (133591/1000000)⟩, ⟨189, true, (32341/250000)⟩, ⟨139, true, (154687/1000000)⟩, ⟨129, true, (107833/1000000)⟩, ⟨57, true, (202213/1000000)⟩, ⟨479, true, (100771/1000000)⟩, ⟨358, true, (208153/1000000)⟩, ⟨126, true, (23923/250000)⟩, ⟨246, true, (37763/250000)⟩, ⟨236, true, (99409/1000000)⟩, ⟨56, true, (6127/25000)⟩, ⟨148, true, (303491/1000000)⟩, ⟨14, true, (214237/500000)⟩, ⟨249, true, (715863/1000000)⟩, ⟨124, true, (715863/1000000)⟩, ⟨35, true, (722609/1000000)⟩, ⟨67, true, (122759/1000000)⟩, ⟨157, true, (199887/1000000)⟩, ⟨378, false, (26543/100000)⟩, ⟨137, false, (439577/1000000)⟩, ⟨27, false, (400107/1000000)⟩, ⟨478, true, (117491/1000000)⟩, ⟨17, true, (121237/500000)⟩, ⟨678, true, (39129/250000)⟩, ⟨467, true, (116013/1000000)⟩, ⟨156, false, (16483/31250)⟩, ⟨469, false, (610161/1000000)⟩, ⟨346, false, (407401/1000000)⟩, ⟨368, false, (285929/1000000)⟩, ⟨268, false, (221437/1000000)⟩, ⟨158, false, (59570624709/100000000000)⟩, ⟨358, false, (353360686973/1000000000000)⟩, ⟨134, false, (102413738979/125000000000)⟩, ⟨345, false, (362297446023/1000000000000)⟩, ⟨259, false, (333963/500000)⟩, ⟨125, false, (748974110301/1000000000000)⟩, ⟨249, false, (431799553443/500000000000)⟩, ⟨124, false, (212735644081/250000000000)⟩, ⟨245, false, (270881688951/500000000000)⟩, ⟨58, false, (36359621853/50000000000)⟩, ⟨15, false, (285296229291/500000000000)⟩, ⟨14, false, (357519/500000)⟩, ⟨45, false, (6842700747/12500000000)⟩, ⟨38, false, (471928964157/1000000000000)⟩, ⟨13, false, (285296229291/500000000000)⟩, ⟨35, false, (797989/1000000)⟩, ⟨34, false, (702667483507/1000000000000)⟩, ⟨28, false, (50929526051/125000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (44684593233/250000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (635750838741/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (63148122121/100000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨89, true, (47999699501/125000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38, 41, 47, 53, 54, 55, 57, 61, 62, 64, 66, 67, 69, 70, 71, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 112, 113, 114, 115, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 81, [68, 27, 78], ⟨37, false, (62847/125000)⟩⟩, ⟨.polynomial 38, [91, 24, 78], ⟨13, true, (319591/1000000)⟩⟩, ⟨.polynomial 39, [92, 41, 15], ⟨37, true, (202233/500000)⟩⟩, ⟨.polynomial 40, [93, 90, 12], ⟨38, true, (96053/250000)⟩⟩, ⟨.polynomial 109, [94, 26, 12], ⟨39, true, (189701/500000)⟩⟩, ⟨.polynomial 82, [94, 32, 26], ⟨45, true, (406637/1000000)⟩⟩, ⟨.polynomial 83, [33, 20, 26], ⟨58, true, (33881/62500)⟩⟩, ⟨.polynomial 43, [24, 91, 85], ⟨235, true, (406719/1000000)⟩⟩]
def state33 : List Endpoint := [⟨235, true, (406719/1000000)⟩, ⟨58, true, (33881/62500)⟩, ⟨45, true, (406637/1000000)⟩, ⟨39, true, (189701/500000)⟩, ⟨38, true, (96053/250000)⟩, ⟨37, true, (202233/500000)⟩, ⟨13, true, (319591/1000000)⟩, ⟨37, false, (62847/125000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 84, [40, 90, 16], ⟨239, true, (330299/1000000)⟩⟩, ⟨.polynomial 44, [14, 93, 30], ⟨245, true, (386563/1000000)⟩⟩, ⟨.polynomial 45, [95, 92, 22], ⟨259, true, (503339/1000000)⟩⟩, ⟨.polynomial 47, [41, 94, 22], ⟨127, true, (404021/1000000)⟩⟩, ⟨.polynomial 48, [95, 94, 22], ⟨279, true, (415659/1000000)⟩⟩, ⟨.polynomial 49, [91, 26, 85], ⟨356, true, (374707/1000000)⟩⟩, ⟨.polynomial 86, [56, 55, 85], ⟨138, false, (612007/1000000)⟩⟩, ⟨.polynomial 87, [36, 62, 87], ⟨456, true, (320437/1000000)⟩⟩]
def state34 : List Endpoint := [⟨456, true, (320437/1000000)⟩, ⟨138, false, (612007/1000000)⟩, ⟨356, true, (374707/1000000)⟩, ⟨279, true, (415659/1000000)⟩, ⟨127, true, (404021/1000000)⟩, ⟨259, true, (503339/1000000)⟩, ⟨245, true, (386563/1000000)⟩, ⟨239, true, (330299/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 50, [63, 44, 26], ⟨469, true, (446443/1000000)⟩⟩, ⟨.polynomial 88, [57, 37, 88], ⟨158, true, (415669/1000000)⟩⟩, ⟨.polynomial 51, [90, 38, 64], ⟨568, true, (186149/500000)⟩⟩, ⟨.polynomial 89, [15, 18], ⟨378, true, (97691/500000)⟩⟩, ⟨.polynomial 90, [17, 86], ⟨78, true, (108939/500000)⟩⟩, ⟨.polynomial 110, [56, 86], ⟨15, true, (199193/1000000)⟩⟩, ⟨.polynomial 52, [14, 83], ⟨234, true, (191327/1000000)⟩⟩, ⟨.polynomial 91, [38], ⟨135, false, (77121/100000)⟩⟩]
def state35 : List Endpoint := [⟨135, false, (77121/100000)⟩, ⟨234, true, (191327/1000000)⟩, ⟨15, true, (199193/1000000)⟩, ⟨78, true, (108939/500000)⟩, ⟨378, true, (97691/500000)⟩, ⟨568, true, (186149/500000)⟩, ⟨158, true, (415669/1000000)⟩, ⟨469, true, (446443/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(0,2,7), 6, 3,4, false⟩, [67, 107, 63, 115, 24, 1, 28], ⟨346, true, (837/3125)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 0,3, true⟩, [95, 32, 112, 116, 118, 91], ⟨36, false, (173843/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [96, 33, 113, 117, 61, 63, 60], ⟨146, true, (442411/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [97, 34, 114, 118, 72, 15, 98], ⟨167, true, (217563/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,4, false⟩, [96, 14, 61, 118, 97, 22], ⟨46, false, (243439/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,5, false⟩, [97, 15, 62, 119, 97], ⟨56, false, (165141/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, false⟩, [98, 16, 63, 120, 97, 93], ⟨16, false, (302663/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,8, false⟩, [99, 17, 64, 121, 27, 60], ⟨368, true, (20467/100000)⟩⟩]
def state36 : List Endpoint := [⟨368, true, (20467/100000)⟩, ⟨16, false, (302663/1000000)⟩, ⟨56, false, (165141/500000)⟩, ⟨46, false, (243439/1000000)⟩, ⟨167, true, (217563/1000000)⟩, ⟨146, true, (442411/1000000)⟩, ⟨36, false, (173843/1000000)⟩, ⟨346, true, (837/3125)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [100, 18, 65, 122, 51, 112, 107], ⟨468, true, (80821/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [99, 1, 120, 123, 71, 26], ⟨56, true, (249227/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,9, true⟩, [100, 2, 121, 124, 29, 120], ⟨69, true, (75219/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [101, 3, 122, 125, 103, 64], ⟨356, false, (442461/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [102, 4, 123, 126, 125, 40, 80], ⟨467, true, (29761/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [103, 5, 124, 127, 15, 116, 19], ⟨156, true, (163941/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [104, 6, 125, 128, 126, 63, 62], ⟨169, true, (56161/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [104, 60, 66, 128, 126, 6, 20], ⟨678, true, (33161/200000)⟩⟩]
def state37 : List Endpoint := [⟨678, true, (33161/200000)⟩, ⟨169, true, (56161/500000)⟩, ⟨156, true, (163941/500000)⟩, ⟨467, true, (29761/250000)⟩, ⟨356, false, (442461/1000000)⟩, ⟨69, true, (75219/500000)⟩, ⟨56, true, (249227/1000000)⟩, ⟨468, true, (80821/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨678, true, (33161/200000)⟩, ⟨169, true, (56161/500000)⟩, ⟨156, true, (163941/500000)⟩, ⟨467, true, (29761/250000)⟩, ⟨356, false, (442461/1000000)⟩, ⟨69, true, (75219/500000)⟩, ⟨56, true, (249227/1000000)⟩, ⟨368, true, (20467/100000)⟩, ⟨16, false, (302663/1000000)⟩, ⟨56, false, (165141/500000)⟩, ⟨46, false, (243439/1000000)⟩, ⟨167, true, (217563/1000000)⟩, ⟨146, true, (442411/1000000)⟩, ⟨36, false, (173843/1000000)⟩, ⟨346, true, (837/3125)⟩, ⟨135, false, (77121/100000)⟩, ⟨78, true, (108939/500000)⟩, ⟨378, true, (97691/500000)⟩, ⟨469, true, (446443/1000000)⟩, ⟨456, true, (320437/1000000)⟩, ⟨138, false, (612007/1000000)⟩, ⟨356, true, (374707/1000000)⟩, ⟨279, true, (415659/1000000)⟩, ⟨127, true, (404021/1000000)⟩, ⟨259, true, (503339/1000000)⟩, ⟨245, true, (386563/1000000)⟩, ⟨239, true, (330299/1000000)⟩, ⟨235, true, (406719/1000000)⟩, ⟨38, true, (96053/250000)⟩, ⟨13, true, (319591/1000000)⟩, ⟨79, true, (266321/1000000)⟩, ⟨168, true, (138689/500000)⟩, ⟨18, true, (354849/1000000)⟩, ⟨247, true, (182139/1000000)⟩, ⟨137, true, (283131/1000000)⟩, ⟨369, true, (13789/100000)⟩, ⟨679, true, (229659/1000000)⟩, ⟨569, true, (317339/1000000)⟩, ⟨367, true, (188707/1000000)⟩, ⟨345, true, (22879/100000)⟩, ⟨46, true, (160167/1000000)⟩, ⟨149, true, (1792/15625)⟩, ⟨48, true, (239183/1000000)⟩, ⟨578, true, (61391/500000)⟩, ⟨16, true, (133591/1000000)⟩, ⟨139, true, (154687/1000000)⟩, ⟨129, true, (107833/1000000)⟩, ⟨246, true, (37763/250000)⟩, ⟨148, true, (303491/1000000)⟩, ⟨14, true, (214237/500000)⟩, ⟨249, true, (715863/1000000)⟩, ⟨124, true, (715863/1000000)⟩, ⟨35, true, (722609/1000000)⟩, ⟨157, true, (199887/1000000)⟩, ⟨156, false, (16483/31250)⟩, ⟨469, false, (610161/1000000)⟩, ⟨346, false, (407401/1000000)⟩, ⟨368, false, (285929/1000000)⟩, ⟨268, false, (221437/1000000)⟩, ⟨158, false, (59570624709/100000000000)⟩, ⟨358, false, (353360686973/1000000000000)⟩, ⟨134, false, (102413738979/125000000000)⟩, ⟨345, false, (362297446023/1000000000000)⟩, ⟨259, false, (333963/500000)⟩, ⟨125, false, (748974110301/1000000000000)⟩, ⟨249, false, (431799553443/500000000000)⟩, ⟨124, false, (212735644081/250000000000)⟩, ⟨58, false, (36359621853/50000000000)⟩, ⟨15, false, (285296229291/500000000000)⟩, ⟨14, false, (357519/500000)⟩, ⟨45, false, (6842700747/12500000000)⟩, ⟨38, false, (471928964157/1000000000000)⟩, ⟨13, false, (285296229291/500000000000)⟩, ⟨35, false, (797989/1000000)⟩, ⟨34, false, (702667483507/1000000000000)⟩, ⟨28, false, (50929526051/125000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (44684593233/250000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (635750838741/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (63148122121/100000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 36, 38, 41, 42, 43, 45, 46, 48, 50, 52, 53, 55, 56, 58, 59, 60, 63, 65, 66, 71, 74, 75, 76, 77, 78, 80, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 127, 128, 129, 130, 131, 132, 133] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [66, 79, 23, 33, 50, 41], ⟨479, true, (20557/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [66, 19, 88, 48, 52, 47], ⟨126, true, (95951/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [67, 1, 24, 35, 98, 51, 94], ⟨17, true, (254467/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,3, false⟩, [66, 40, 90, 93, 30, 29], ⟨236, true, (5131/50000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [67, 41, 91, 94, 29, 54], ⟨246, true, (76749/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,1, true⟩, [68, 42, 92, 95, 71, 86, 46], ⟨146, false, (286561/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [21, 59, 40, 89, 91, 86, 54], ⟨478, true, (118383/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,3, true⟩, [11, 84, 45, 90, 80, 20], ⟨37, false, (249537/500000)⟩⟩]
def state38 : List Endpoint := [⟨37, false, (249537/500000)⟩, ⟨478, true, (118383/1000000)⟩, ⟨146, false, (286561/500000)⟩, ⟨246, true, (76749/500000)⟩, ⟨236, true, (5131/50000)⟩, ⟨17, true, (254467/1000000)⟩, ⟨126, true, (95951/1000000)⟩, ⟨479, true, (20557/200000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [12, 85, 46, 91, 60, 14], ⟨57, true, (51067/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [13, 86, 47, 92, 37, 76, 100], ⟨78, false, (160597/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,1, false⟩, [14, 87, 48, 93, 25, 92], ⟨137, false, (85493/200000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,6, false⟩, [15, 88, 49, 94, 15], ⟨367, false, (256461/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,8, true⟩, [16, 89, 50, 95, 72, 69], ⟨378, false, (66229/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,5, false⟩, [17, 90, 51, 96, 52, 32], ⟨457, true, (1443/12500)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [18, 91, 52, 97, 98, 16], ⟨157, true, (12659/62500)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 1,9, true⟩, [19, 92, 53, 98, 60, 93, 16], ⟨179, true, (110027/1000000)⟩⟩]
def state39 : List Endpoint := [⟨179, true, (110027/1000000)⟩, ⟨157, true, (12659/62500)⟩, ⟨457, true, (1443/12500)⟩, ⟨378, false, (66229/250000)⟩, ⟨367, false, (256461/1000000)⟩, ⟨137, false, (85493/200000)⟩, ⟨78, false, (160597/500000)⟩, ⟨57, true, (51067/250000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [75, 92, 59, 1, 22, 60, 107], ⟨67, true, (31439/250000)⟩⟩, ⟨.polynomial 53, [0, 94], ⟨35, true, (362803/500000)⟩⟩, ⟨.polynomial 54, [106, 21], ⟨124, true, (359447/500000)⟩⟩, ⟨.polynomial 55, [107, 22], ⟨249, true, (359447/500000)⟩⟩, ⟨.polynomial 56, [115, 60, 15], ⟨24, true, (81333/200000)⟩⟩, ⟨.polynomial 58, [115, 61, 35], ⟨34, true, (521007/1000000)⟩⟩, ⟨.polynomial 111, [116, 5, 60], ⟨37, true, (407463/1000000)⟩⟩, ⟨.polynomial 1, [117, 114, 30], ⟨38, true, (39067/100000)⟩⟩]
def state40 : List Endpoint := [⟨38, true, (39067/100000)⟩, ⟨37, true, (407463/1000000)⟩, ⟨34, true, (521007/1000000)⟩, ⟨24, true, (81333/200000)⟩, ⟨249, true, (359447/500000)⟩, ⟨124, true, (359447/500000)⟩, ⟨35, true, (362803/500000)⟩, ⟨67, true, (31439/250000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 112, [118, 29, 59], ⟨39, true, (23833/62500)⟩⟩, ⟨.polynomial 2, [118, 22, 104], ⟨14, true, (440467/1000000)⟩⟩, ⟨.polynomial 113, [119, 56, 25], ⟨49, true, (231053/500000)⟩⟩, ⟨.polynomial 93, [18, 43, 70], ⟨58, true, (17029/31250)⟩⟩, ⟨.polynomial 94, [24, 115, 63], ⟨239, true, (33351/100000)⟩⟩, ⟨.polynomial 61, [62, 118, 15], ⟨245, true, (390579/1000000)⟩⟩, ⟨.polynomial 5, [28, 118, 41], ⟨127, true, (203257/500000)⟩⟩, ⟨.polynomial 63, [17, 34, 108], ⟨456, true, (81871/250000)⟩⟩]
def state41 : List Endpoint := [⟨456, true, (81871/250000)⟩, ⟨127, true, (203257/500000)⟩, ⟨245, true, (390579/1000000)⟩, ⟨239, true, (33351/100000)⟩, ⟨58, true, (17029/31250)⟩, ⟨49, true, (231053/500000)⟩, ⟨14, true, (440467/1000000)⟩, ⟨39, true, (23833/62500)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨456, true, (81871/250000)⟩, ⟨127, true, (203257/500000)⟩, ⟨245, true, (390579/1000000)⟩, ⟨239, true, (33351/100000)⟩, ⟨58, true, (17029/31250)⟩, ⟨49, true, (231053/500000)⟩, ⟨14, true, (440467/1000000)⟩, ⟨39, true, (23833/62500)⟩, ⟨38, true, (39067/100000)⟩, ⟨37, true, (407463/1000000)⟩, ⟨34, true, (521007/1000000)⟩, ⟨24, true, (81333/200000)⟩, ⟨249, true, (359447/500000)⟩, ⟨124, true, (359447/500000)⟩, ⟨35, true, (362803/500000)⟩, ⟨67, true, (31439/250000)⟩, ⟨179, true, (110027/1000000)⟩, ⟨157, true, (12659/62500)⟩, ⟨378, false, (66229/250000)⟩, ⟨367, false, (256461/1000000)⟩, ⟨137, false, (85493/200000)⟩, ⟨78, false, (160597/500000)⟩, ⟨37, false, (249537/500000)⟩, ⟨478, true, (118383/1000000)⟩, ⟨146, false, (286561/500000)⟩, ⟨17, true, (254467/1000000)⟩, ⟨479, true, (20557/200000)⟩, ⟨678, true, (33161/200000)⟩, ⟨169, true, (56161/500000)⟩, ⟨467, true, (29761/250000)⟩, ⟨356, false, (442461/1000000)⟩, ⟨16, false, (302663/1000000)⟩, ⟨56, false, (165141/500000)⟩, ⟨46, false, (243439/1000000)⟩, ⟨146, true, (442411/1000000)⟩, ⟨378, true, (97691/500000)⟩, ⟨138, false, (612007/1000000)⟩, ⟨356, true, (374707/1000000)⟩, ⟨279, true, (415659/1000000)⟩, ⟨259, true, (503339/1000000)⟩, ⟨235, true, (406719/1000000)⟩, ⟨13, true, (319591/1000000)⟩, ⟨168, true, (138689/500000)⟩, ⟨18, true, (354849/1000000)⟩, ⟨369, true, (13789/100000)⟩, ⟨679, true, (229659/1000000)⟩, ⟨345, true, (22879/100000)⟩, ⟨46, true, (160167/1000000)⟩, ⟨149, true, (1792/15625)⟩, ⟨48, true, (239183/1000000)⟩, ⟨578, true, (61391/500000)⟩, ⟨129, true, (107833/1000000)⟩, ⟨156, false, (16483/31250)⟩, ⟨469, false, (610161/1000000)⟩, ⟨346, false, (407401/1000000)⟩, ⟨368, false, (285929/1000000)⟩, ⟨268, false, (221437/1000000)⟩, ⟨158, false, (59570624709/100000000000)⟩, ⟨358, false, (353360686973/1000000000000)⟩, ⟨134, false, (102413738979/125000000000)⟩, ⟨345, false, (362297446023/1000000000000)⟩, ⟨259, false, (333963/500000)⟩, ⟨125, false, (748974110301/1000000000000)⟩, ⟨249, false, (431799553443/500000000000)⟩, ⟨124, false, (212735644081/250000000000)⟩, ⟨58, false, (36359621853/50000000000)⟩, ⟨15, false, (285296229291/500000000000)⟩, ⟨14, false, (357519/500000)⟩, ⟨45, false, (6842700747/12500000000)⟩, ⟨38, false, (471928964157/1000000000000)⟩, ⟨13, false, (285296229291/500000000000)⟩, ⟨35, false, (797989/1000000)⟩, ⟨34, false, (702667483507/1000000000000)⟩, ⟨28, false, (50929526051/125000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (44684593233/250000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (635750838741/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (63148122121/100000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 24, 25, 26, 29, 31, 32, 33, 35, 36, 40, 41, 42, 44, 49, 52, 53, 54, 56, 59, 61, 63, 64, 67, 68, 71, 72, 73, 74, 75, 78, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.polynomial 64, [77, 23, 74], ⟨148, true, (304383/1000000)⟩⟩, ⟨.polynomial 95, [30, 27, 46], ⟨469, true, (14109/31250)⟩⟩, ⟨.polynomial 96, [19, 52, 76], ⟨158, true, (209163/500000)⟩⟩, ⟨.polynomial 65, [78, 53, 30], ⟨568, true, (381587/1000000)⟩⟩, ⟨.polynomial 114, [12, 9, 11, 53, 76], ⟨89, true, (386723/1000000)⟩⟩, ⟨.polynomial 7, [19, 94, 97, 9, 74], ⟨56, true, (2003/8000)⟩⟩, ⟨.polynomial 97, [46, 91, 9, 94, 67], ⟨236, true, (103067/1000000)⟩⟩, ⟨.polynomial 9, [9, 92, 19, 95, 68], ⟨246, true, (154479/1000000)⟩⟩]
def state42 : List Endpoint := [⟨246, true, (154479/1000000)⟩, ⟨236, true, (103067/1000000)⟩, ⟨56, true, (2003/8000)⟩, ⟨89, true, (386723/1000000)⟩, ⟨568, true, (381587/1000000)⟩, ⟨158, true, (209163/500000)⟩, ⟨469, true, (14109/31250)⟩, ⟨148, true, (304383/1000000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 67, [21, 93, 0, 59, 71], ⟨126, true, (19341/200000)⟩⟩, ⟨.polynomial 11, [23, 92, 17, 55, 81], ⟨358, true, (111619/500000)⟩⟩, ⟨.polynomial 71, [24, 85, 4, 91, 40], ⟨57, true, (205139/1000000)⟩⟩, ⟨.polynomial 14, [105, 59, 101, 24, 78], ⟨129, true, (54209/500000)⟩⟩, ⟨.polynomial 15, [53, 88, 102, 94, 78], ⟨139, true, (155709/1000000)⟩⟩, ⟨.polynomial 115, [92, 41, 47, 89, 65], ⟨149, true, (116067/1000000)⟩⟩, ⟨.polynomial 98, [11, 42, 90, 56, 66], ⟨189, true, (137989/1000000)⟩⟩, ⟨.polynomial 116, [107, 15, 62, 52, 47], ⟨346, true, (136961/500000)⟩⟩]
def state43 : List Endpoint := [⟨346, true, (136961/500000)⟩, ⟨189, true, (137989/1000000)⟩, ⟨149, true, (116067/1000000)⟩, ⟨139, true, (155709/1000000)⟩, ⟨129, true, (54209/500000)⟩, ⟨57, true, (205139/1000000)⟩, ⟨358, true, (111619/500000)⟩, ⟨126, true, (19341/200000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 74, [108, 50, 63, 96, 70], ⟨16, true, (68777/500000)⟩⟩, ⟨.polynomial 99, [109, 15, 64, 61, 71], ⟨69, true, (78637/500000)⟩⟩, ⟨.polynomial 117, [110, 14, 107, 55, 50], ⟨368, true, (42591/200000)⟩⟩, ⟨.polynomial 117, [51, 74, 108, 56, 15], ⟨36, false, (156163/1000000)⟩⟩, ⟨.polynomial 100, [29, 43, 111, 55, 41], ⟨347, true, (206751/1000000)⟩⟩, ⟨.polynomial 101, [0, 96, 102, 50, 40], ⟨457, true, (59071/500000)⟩⟩, ⟨.polynomial 102, [103, 49, 57, 97, 41], ⟨578, true, (4093/31250)⟩⟩, ⟨.polynomial 18, [63, 114, 104, 34, 110, 33, 91], ⟨237, true, (113349/500000)⟩⟩]
def state44 : List Endpoint := [⟨237, true, (113349/500000)⟩, ⟨578, true, (4093/31250)⟩, ⟨457, true, (59071/500000)⟩, ⟨347, true, (206751/1000000)⟩, ⟨36, false, (156163/1000000)⟩, ⟨368, true, (42591/200000)⟩, ⟨69, true, (78637/500000)⟩, ⟨16, true, (68777/500000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 19, [108, 113, 23, 116, 107, 7, 57], ⟨138, true, (410073/1000000)⟩⟩, ⟨.polynomial 19, [109, 114, 24, 117, 108, 8, 61], ⟨46, true, (32623/200000)⟩⟩, ⟨.polynomial 75, [104, 35, 16, 117, 109, 15, 47], ⟨345, true, (60503/250000)⟩⟩, ⟨.polynomial 76, [26, 36, 2, 118, 110, 52, 86], ⟨78, true, (226809/1000000)⟩⟩, ⟨.polynomial 21, [21, 0, 114, 36, 4, 117, 101], ⟨367, true, (49573/250000)⟩⟩, ⟨.polynomial 22, [117, 24, 114, 33, 68, 118, 102], ⟨569, true, (65509/200000)⟩⟩, ⟨.polynomial 23, [21, 2, 116, 73, 31, 119, 103], ⟨167, true, (227619/1000000)⟩⟩, ⟨.polynomial 24, [117, 26, 69, 120, 116, 3, 104], ⟨679, true, (234919/1000000)⟩⟩]
def state45 : List Endpoint := [⟨679, true, (234919/1000000)⟩, ⟨167, true, (227619/1000000)⟩, ⟨569, true, (65509/200000)⟩, ⟨367, true, (49573/250000)⟩, ⟨78, true, (226809/1000000)⟩, ⟨345, true, (60503/250000)⟩, ⟨46, true, (32623/200000)⟩, ⟨138, true, (410073/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨679, true, (234919/1000000)⟩, ⟨167, true, (227619/1000000)⟩, ⟨569, true, (65509/200000)⟩, ⟨367, true, (49573/250000)⟩, ⟨78, true, (226809/1000000)⟩, ⟨345, true, (60503/250000)⟩, ⟨46, true, (32623/200000)⟩, ⟨138, true, (410073/1000000)⟩, ⟨237, true, (113349/500000)⟩, ⟨578, true, (4093/31250)⟩, ⟨457, true, (59071/500000)⟩, ⟨347, true, (206751/1000000)⟩, ⟨36, false, (156163/1000000)⟩, ⟨368, true, (42591/200000)⟩, ⟨69, true, (78637/500000)⟩, ⟨16, true, (68777/500000)⟩, ⟨346, true, (136961/500000)⟩, ⟨189, true, (137989/1000000)⟩, ⟨149, true, (116067/1000000)⟩, ⟨139, true, (155709/1000000)⟩, ⟨129, true, (54209/500000)⟩, ⟨57, true, (205139/1000000)⟩, ⟨358, true, (111619/500000)⟩, ⟨126, true, (19341/200000)⟩, ⟨236, true, (103067/1000000)⟩, ⟨56, true, (2003/8000)⟩, ⟨148, true, (304383/1000000)⟩, ⟨14, true, (440467/1000000)⟩, ⟨38, true, (39067/100000)⟩, ⟨34, true, (521007/1000000)⟩, ⟨24, true, (81333/200000)⟩, ⟨249, true, (359447/500000)⟩, ⟨124, true, (359447/500000)⟩, ⟨35, true, (362803/500000)⟩, ⟨67, true, (31439/250000)⟩, ⟨179, true, (110027/1000000)⟩, ⟨157, true, (12659/62500)⟩, ⟨378, false, (66229/250000)⟩, ⟨137, false, (85493/200000)⟩, ⟨37, false, (249537/500000)⟩, ⟨478, true, (118383/1000000)⟩, ⟨146, false, (286561/500000)⟩, ⟨17, true, (254467/1000000)⟩, ⟨678, true, (33161/200000)⟩, ⟨169, true, (56161/500000)⟩, ⟨467, true, (29761/250000)⟩, ⟨356, false, (442461/1000000)⟩, ⟨16, false, (302663/1000000)⟩, ⟨378, true, (97691/500000)⟩, ⟨279, true, (415659/1000000)⟩, ⟨259, true, (503339/1000000)⟩, ⟨235, true, (406719/1000000)⟩, ⟨156, false, (16483/31250)⟩, ⟨469, false, (610161/1000000)⟩, ⟨346, false, (407401/1000000)⟩, ⟨368, false, (285929/1000000)⟩, ⟨268, false, (221437/1000000)⟩, ⟨158, false, (59570624709/100000000000)⟩, ⟨358, false, (353360686973/1000000000000)⟩, ⟨134, false, (102413738979/125000000000)⟩, ⟨345, false, (362297446023/1000000000000)⟩, ⟨259, false, (333963/500000)⟩, ⟨125, false, (748974110301/1000000000000)⟩, ⟨249, false, (431799553443/500000000000)⟩, ⟨124, false, (212735644081/250000000000)⟩, ⟨58, false, (36359621853/50000000000)⟩, ⟨15, false, (285296229291/500000000000)⟩, ⟨45, false, (6842700747/12500000000)⟩, ⟨38, false, (471928964157/1000000000000)⟩, ⟨13, false, (285296229291/500000000000)⟩, ⟨35, false, (797989/1000000)⟩, ⟨34, false, (702667483507/1000000000000)⟩, ⟨28, false, (50929526051/125000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (635750838741/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (63148122121/100000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 31, 38, 40, 42, 43, 44, 45, 46, 47, 48, 49, 50, 52, 54, 55, 56, 57, 59, 60, 61, 62, 63, 67, 70, 71, 72, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.polynomial 77, [78, 50, 44, 51, 19, 86, 62], ⟨369, true, (35707/250000)⟩⟩, ⟨.polynomial 118, [30, 85, 12, 92, 90, 25, 40], ⟨246, true, (7741/50000)⟩⟩, ⟨.polynomial 78, [50, 93, 6, 26, 30, 86, 41], ⟨268, true, (156047/1000000)⟩⟩, ⟨.polynomial 28, [76, 27, 51, 26, 10, 87, 59], ⟨137, true, (75209/250000)⟩⟩, ⟨.polynomial 105, [2, 83, 49, 55, 88, 9, 50], ⟨247, true, (48209/250000)⟩⟩, ⟨.polynomial 119, [49, 15, 7, 81, 80, 50, 57], ⟨479, true, (1039/10000)⟩⟩, ⟨.polynomial 120, [35, 79, 87, 48, 34, 82, 44], ⟨48, true, (63427/250000)⟩⟩, ⟨.polynomial 107, [37, 42, 34, 56, 99, 1, 71], ⟨79, true, (279091/1000000)⟩⟩]
def state46 : List Endpoint := [⟨79, true, (279091/1000000)⟩, ⟨48, true, (63427/250000)⟩, ⟨479, true, (1039/10000)⟩, ⟨247, true, (48209/250000)⟩, ⟨137, true, (75209/250000)⟩, ⟨268, true, (156047/1000000)⟩, ⟨246, true, (7741/50000)⟩, ⟨369, true, (35707/250000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 108, [98, 14, 24], ⟨34, true, (530037/1000000)⟩⟩, ⟨.polynomial 38, [99, 24, 87], ⟨13, true, (161777/500000)⟩⟩, ⟨.polynomial 39, [100, 44, 13], ⟨37, true, (52131/125000)⟩⟩, ⟨.polynomial 40, [101, 98, 24], ⟨38, true, (79791/200000)⟩⟩, ⟨.polynomial 109, [102, 26, 11], ⟨39, true, (196551/500000)⟩⟩, ⟨.polynomial 82, [102, 34, 23], ⟨45, true, (416281/1000000)⟩⟩, ⟨.polynomial 121, [20, 61, 55], ⟨14, false, (71267/100000)⟩⟩, ⟨.polynomial 83, [36, 19, 24], ⟨58, true, (140731/250000)⟩⟩]
def state47 : List Endpoint := [⟨58, true, (140731/250000)⟩, ⟨14, false, (71267/100000)⟩, ⟨45, true, (416281/1000000)⟩, ⟨39, true, (196551/500000)⟩, ⟨38, true, (79791/200000)⟩, ⟨37, true, (52131/125000)⟩, ⟨13, true, (161777/500000)⟩, ⟨34, true, (530037/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 43, [24, 101, 95], ⟨235, true, (206349/500000)⟩⟩, ⟨.polynomial 84, [41, 100, 16], ⟨239, true, (67779/200000)⟩⟩, ⟨.polynomial 44, [13, 103, 28], ⟨245, true, (201989/500000)⟩⟩, ⟨.polynomial 45, [105, 102, 21], ⟨259, true, (102709/200000)⟩⟩, ⟨.polynomial 47, [43, 104, 21], ⟨127, true, (104331/250000)⟩⟩, ⟨.polynomial 48, [105, 104, 21], ⟨279, true, (420919/1000000)⟩⟩, ⟨.polynomial 49, [101, 25, 96], ⟨356, true, (96073/250000)⟩⟩, ⟨.polynomial 86, [61, 60, 96], ⟨138, false, (599381/1000000)⟩⟩]
def state48 : List Endpoint := [⟨138, false, (599381/1000000)⟩, ⟨356, true, (96073/250000)⟩, ⟨279, true, (420919/1000000)⟩, ⟨127, true, (104331/250000)⟩, ⟨259, true, (102709/200000)⟩, ⟨245, true, (201989/500000)⟩, ⟨239, true, (67779/200000)⟩, ⟨235, true, (206349/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 50, [69, 18, 24], ⟨469, true, (457863/1000000)⟩⟩, ⟨.polynomial 88, [61, 34, 98], ⟨158, true, (10663/25000)⟩⟩, ⟨.polynomial 51, [100, 35, 69], ⟨568, true, (389781/1000000)⟩⟩, ⟨.polynomial 89, [15, 66], ⟨378, true, (204323/1000000)⟩⟩, ⟨.polynomial 110, [55, 95], ⟨15, true, (204769/1000000)⟩⟩, ⟨.polynomial 91, [34], ⟨135, false, (189497/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [102, 27, 117, 121, 57, 62, 56], ⟨146, true, (451117/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [103, 28, 118, 122, 120, 26, 71], ⟨467, true, (60791/500000)⟩⟩]
def state49 : List Endpoint := [⟨467, true, (60791/500000)⟩, ⟨146, true, (451117/1000000)⟩, ⟨135, false, (189497/250000)⟩, ⟨15, true, (204769/1000000)⟩, ⟨378, true, (204323/1000000)⟩, ⟨568, true, (389781/1000000)⟩, ⟨158, true, (10663/25000)⟩, ⟨469, true, (457863/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [104, 29, 119, 123, 74, 11, 105], ⟨167, true, (22887/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,4, false⟩, [103, 10, 58, 123, 104, 19], ⟨46, false, (1871/8000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,5, false⟩, [104, 11, 59, 124, 104], ⟨56, false, (320697/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, false⟩, [105, 12, 60, 125, 104, 101], ⟨16, false, (29581/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,4, false⟩, [106, 13, 61, 126, 27, 41], ⟨346, true, (283457/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,8, false⟩, [107, 14, 62, 127, 25, 59], ⟨368, true, (218143/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [108, 15, 63, 128, 31, 119, 115], ⟨468, true, (170393/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,5, false⟩, [109, 118, 60, 28, 109], ⟨57, false, (287941/1000000)⟩⟩]
def state50 : List Endpoint := [⟨57, false, (287941/1000000)⟩, ⟨468, true, (170393/1000000)⟩, ⟨368, true, (218143/1000000)⟩, ⟨346, true, (283457/1000000)⟩, ⟨16, false, (29581/100000)⟩, ⟨56, false, (320697/1000000)⟩, ⟨46, false, (1871/8000)⟩, ⟨167, true, (22887/100000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨57, false, (287941/1000000)⟩, ⟨468, true, (170393/1000000)⟩, ⟨368, true, (218143/1000000)⟩, ⟨346, true, (283457/1000000)⟩, ⟨16, false, (29581/100000)⟩, ⟨56, false, (320697/1000000)⟩, ⟨46, false, (1871/8000)⟩, ⟨167, true, (22887/100000)⟩, ⟨467, true, (60791/500000)⟩, ⟨146, true, (451117/1000000)⟩, ⟨135, false, (189497/250000)⟩, ⟨15, true, (204769/1000000)⟩, ⟨378, true, (204323/1000000)⟩, ⟨568, true, (389781/1000000)⟩, ⟨158, true, (10663/25000)⟩, ⟨469, true, (457863/1000000)⟩, ⟨138, false, (599381/1000000)⟩, ⟨356, true, (96073/250000)⟩, ⟨279, true, (420919/1000000)⟩, ⟨127, true, (104331/250000)⟩, ⟨259, true, (102709/200000)⟩, ⟨245, true, (201989/500000)⟩, ⟨239, true, (67779/200000)⟩, ⟨235, true, (206349/500000)⟩, ⟨58, true, (140731/250000)⟩, ⟨14, false, (71267/100000)⟩, ⟨39, true, (196551/500000)⟩, ⟨38, true, (79791/200000)⟩, ⟨13, true, (161777/500000)⟩, ⟨79, true, (279091/1000000)⟩, ⟨48, true, (63427/250000)⟩, ⟨247, true, (48209/250000)⟩, ⟨137, true, (75209/250000)⟩, ⟨246, true, (7741/50000)⟩, ⟨369, true, (35707/250000)⟩, ⟨679, true, (234919/1000000)⟩, ⟨569, true, (65509/200000)⟩, ⟨367, true, (49573/250000)⟩, ⟨78, true, (226809/1000000)⟩, ⟨345, true, (60503/250000)⟩, ⟨46, true, (32623/200000)⟩, ⟨578, true, (4093/31250)⟩, ⟨457, true, (59071/500000)⟩, ⟨36, false, (156163/1000000)⟩, ⟨16, true, (68777/500000)⟩, ⟨189, true, (137989/1000000)⟩, ⟨149, true, (116067/1000000)⟩, ⟨139, true, (155709/1000000)⟩, ⟨129, true, (54209/500000)⟩, ⟨57, true, (205139/1000000)⟩, ⟨358, true, (111619/500000)⟩, ⟨148, true, (304383/1000000)⟩, ⟨14, true, (440467/1000000)⟩, ⟨249, true, (359447/500000)⟩, ⟨124, true, (359447/500000)⟩, ⟨35, true, (362803/500000)⟩, ⟨157, true, (12659/62500)⟩, ⟨156, false, (16483/31250)⟩, ⟨469, false, (610161/1000000)⟩, ⟨346, false, (407401/1000000)⟩, ⟨368, false, (285929/1000000)⟩, ⟨268, false, (221437/1000000)⟩, ⟨158, false, (59570624709/100000000000)⟩, ⟨358, false, (353360686973/1000000000000)⟩, ⟨134, false, (102413738979/125000000000)⟩, ⟨345, false, (362297446023/1000000000000)⟩, ⟨259, false, (333963/500000)⟩, ⟨125, false, (748974110301/1000000000000)⟩, ⟨249, false, (431799553443/500000000000)⟩, ⟨124, false, (212735644081/250000000000)⟩, ⟨58, false, (36359621853/50000000000)⟩, ⟨15, false, (285296229291/500000000000)⟩, ⟨45, false, (6842700747/12500000000)⟩, ⟨38, false, (471928964157/1000000000000)⟩, ⟨35, false, (797989/1000000)⟩, ⟨34, false, (702667483507/1000000000000)⟩, ⟨28, false, (50929526051/125000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (635750838741/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (63148122121/100000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 30, 32, 33, 35, 36, 38, 39, 40, 42, 43, 44, 45, 46, 49, 50, 52, 55, 57, 58, 59, 60, 61, 62, 66, 67, 71, 72, 73, 76, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [73, 2, 91, 94, 55, 24], ⟨56, true, (126961/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [74, 3, 92, 95, 75, 51], ⟨356, false, (6867/15625)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [75, 4, 93, 96, 13, 86, 16], ⟨156, true, (166699/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [76, 5, 94, 97, 95, 50, 48], ⟨169, true, (114223/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [76, 46, 53, 97, 95, 5, 17], ⟨678, true, (86211/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [74, 85, 24, 36, 58, 51], ⟨479, true, (10487/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [74, 21, 93, 39, 60, 54], ⟨126, true, (96853/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [75, 1, 25, 38, 103, 59, 99], ⟨17, true, (52471/200000)⟩⟩]
def state51 : List Endpoint := [⟨17, true, (52471/200000)⟩, ⟨126, true, (96853/1000000)⟩, ⟨479, true, (10487/100000)⟩, ⟨678, true, (86211/500000)⟩, ⟨169, true, (114223/1000000)⟩, ⟨156, true, (166699/500000)⟩, ⟨356, false, (6867/15625)⟩, ⟨56, true, (126961/500000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(2,5,9), 6, 2,3, false⟩, [74, 44, 95, 98, 31, 30], ⟨236, true, (104649/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [75, 45, 96, 99, 30, 62], ⟨246, true, (31269/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [20, 66, 42, 93, 95, 91, 61], ⟨478, true, (23787/200000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,3, true⟩, [9, 89, 48, 94, 85, 54], ⟨37, false, (49331/100000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [10, 90, 49, 95, 67, 11], ⟨57, true, (207277/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,6, true⟩, [11, 91, 50, 96, 107, 18], ⟨67, false, (41323/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [12, 92, 51, 97, 41, 84, 105], ⟨78, false, (4927/15625)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,4, true⟩, [13, 93, 52, 98, 80, 74], ⟨347, false, (300841/1000000)⟩⟩]
def state52 : List Endpoint := [⟨347, false, (300841/1000000)⟩, ⟨78, false, (4927/15625)⟩, ⟨67, false, (41323/250000)⟩, ⟨57, true, (207277/1000000)⟩, ⟨37, false, (49331/100000)⟩, ⟨478, true, (23787/200000)⟩, ⟨246, true, (31269/200000)⟩, ⟨236, true, (104649/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 3,1, false⟩, [14, 94, 53, 99, 26, 98], ⟨137, false, (417513/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,6, false⟩, [15, 95, 54, 100, 15], ⟨367, false, (15843/62500)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,8, true⟩, [16, 96, 55, 101, 81, 78], ⟨378, false, (264317/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [17, 97, 56, 102, 103, 16], ⟨157, true, (205081/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 1,9, true⟩, [18, 98, 57, 103, 67, 99, 16], ⟨179, true, (2769/25000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [83, 98, 62, 1, 20, 65, 112], ⟨67, true, (63959/500000)⟩⟩, ⟨.polynomial 54, [110, 30], ⟨124, true, (90179/125000)⟩⟩, ⟨.polynomial 56, [118, 63, 13], ⟨24, true, (20623/50000)⟩⟩]
def state53 : List Endpoint := [⟨24, true, (20623/50000)⟩, ⟨124, true, (90179/125000)⟩, ⟨67, true, (63959/500000)⟩, ⟨179, true, (2769/25000)⟩, ⟨157, true, (205081/1000000)⟩, ⟨378, false, (264317/1000000)⟩, ⟨367, false, (15843/62500)⟩, ⟨137, false, (417513/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨24, true, (20623/50000)⟩, ⟨124, true, (90179/125000)⟩, ⟨67, true, (63959/500000)⟩, ⟨179, true, (2769/25000)⟩, ⟨378, false, (264317/1000000)⟩, ⟨367, false, (15843/62500)⟩, ⟨137, false, (417513/1000000)⟩, ⟨347, false, (300841/1000000)⟩, ⟨78, false, (4927/15625)⟩, ⟨67, false, (41323/250000)⟩, ⟨57, true, (207277/1000000)⟩, ⟨37, false, (49331/100000)⟩, ⟨478, true, (23787/200000)⟩, ⟨236, true, (104649/1000000)⟩, ⟨17, true, (52471/200000)⟩, ⟨126, true, (96853/1000000)⟩, ⟨479, true, (10487/100000)⟩, ⟨678, true, (86211/500000)⟩, ⟨169, true, (114223/1000000)⟩, ⟨156, true, (166699/500000)⟩, ⟨356, false, (6867/15625)⟩, ⟨56, true, (126961/500000)⟩, ⟨57, false, (287941/1000000)⟩, ⟨368, true, (218143/1000000)⟩, ⟨346, true, (283457/1000000)⟩, ⟨16, false, (29581/100000)⟩, ⟨56, false, (320697/1000000)⟩, ⟨46, false, (1871/8000)⟩, ⟨167, true, (22887/100000)⟩, ⟨467, true, (60791/500000)⟩, ⟨146, true, (451117/1000000)⟩, ⟨378, true, (204323/1000000)⟩, ⟨138, false, (599381/1000000)⟩, ⟨356, true, (96073/250000)⟩, ⟨279, true, (420919/1000000)⟩, ⟨259, true, (102709/200000)⟩, ⟨235, true, (206349/500000)⟩, ⟨14, false, (71267/100000)⟩, ⟨39, true, (196551/500000)⟩, ⟨13, true, (161777/500000)⟩, ⟨79, true, (279091/1000000)⟩, ⟨48, true, (63427/250000)⟩, ⟨369, true, (35707/250000)⟩, ⟨679, true, (234919/1000000)⟩, ⟨367, true, (49573/250000)⟩, ⟨78, true, (226809/1000000)⟩, ⟨345, true, (60503/250000)⟩, ⟨46, true, (32623/200000)⟩, ⟨578, true, (4093/31250)⟩, ⟨149, true, (116067/1000000)⟩, ⟨156, false, (16483/31250)⟩, ⟨469, false, (610161/1000000)⟩, ⟨346, false, (407401/1000000)⟩, ⟨368, false, (285929/1000000)⟩, ⟨268, false, (221437/1000000)⟩, ⟨134, false, (102413738979/125000000000)⟩, ⟨259, false, (333963/500000)⟩, ⟨125, false, (748974110301/1000000000000)⟩, ⟨249, false, (431799553443/500000000000)⟩, ⟨124, false, (212735644081/250000000000)⟩, ⟨58, false, (36359621853/50000000000)⟩, ⟨15, false, (285296229291/500000000000)⟩, ⟨45, false, (6842700747/12500000000)⟩, ⟨38, false, (471928964157/1000000000000)⟩, ⟨35, false, (797989/1000000)⟩, ⟨34, false, (702667483507/1000000000000)⟩, ⟨28, false, (50929526051/125000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (635750838741/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (63148122121/100000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 29, 30, 31, 32, 33, 36, 40, 41, 42, 44, 47, 49, 50, 52, 53, 54, 58, 59, 61, 62, 63, 64, 65, 70, 81, 82, 83, 84, 85, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.polynomial 57, [85, 2, 78], ⟨27, true, (156959/500000)⟩⟩, ⟨.polynomial 58, [85, 48, 25], ⟨34, true, (134893/250000)⟩⟩, ⟨.polynomial 122, [86, 23, 35], ⟨35, true, (365607/500000)⟩⟩, ⟨.polynomial 111, [87, 5, 47], ⟨37, true, (41921/100000)⟩⟩, ⟨.polynomial 1, [88, 85, 27], ⟨38, true, (404143/1000000)⟩⟩, ⟨.polynomial 2, [88, 19, 75], ⟨14, true, (89671/200000)⟩⟩, ⟨.polynomial 113, [89, 46, 22], ⟨49, true, (476961/1000000)⟩⟩, ⟨.polynomial 93, [17, 52, 55], ⟨58, true, (282531/500000)⟩⟩]
def state54 : List Endpoint := [⟨58, true, (282531/500000)⟩, ⟨49, true, (476961/1000000)⟩, ⟨14, true, (89671/200000)⟩, ⟨38, true, (404143/1000000)⟩, ⟨37, true, (41921/100000)⟩, ⟨35, true, (365607/500000)⟩, ⟨34, true, (134893/250000)⟩, ⟨27, true, (156959/500000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 94, [21, 85, 50], ⟨239, true, (340477/1000000)⟩⟩, ⟨.polynomial 4, [89, 24, 28], ⟨125, true, (523251/1000000)⟩⟩, ⟨.polynomial 5, [25, 88, 38], ⟨127, true, (418723/1000000)⟩⟩, ⟨.polynomial 64, [81, 23, 78], ⟨148, true, (60987/200000)⟩⟩, ⟨.polynomial 95, [41, 28, 55], ⟨469, true, (461371/1000000)⟩⟩, ⟨.polynomial 65, [81, 61, 30], ⟨568, true, (198199/500000)⟩⟩, ⟨.polynomial 66, [53, 55, 9, 8, 79], ⟨18, true, (374697/1000000)⟩⟩, ⟨.polynomial 114, [10, 8, 53, 56, 80], ⟨89, true, (416261/1000000)⟩⟩]
def state55 : List Endpoint := [⟨89, true, (416261/1000000)⟩, ⟨18, true, (374697/1000000)⟩, ⟨568, true, (198199/500000)⟩, ⟨469, true, (461371/1000000)⟩, ⟨148, true, (60987/200000)⟩, ⟨127, true, (418723/1000000)⟩, ⟨125, true, (523251/1000000)⟩, ⟨239, true, (340477/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 7, [13, 97, 100, 8, 79], ⟨56, true, (31931/125000)⟩⟩, ⟨.polynomial 97, [53, 94, 8, 97, 73], ⟨236, true, (104869/1000000)⟩⟩, ⟨.polynomial 11, [15, 93, 13, 64, 83], ⟨358, true, (58993/250000)⟩⟩, ⟨.polynomial 123, [58, 0, 14, 93, 83], ⟨138, true, (208827/500000)⟩⟩, ⟨.polynomial 71, [17, 88, 3, 93, 40], ⟨57, true, (208787/1000000)⟩⟩, ⟨.polynomial 14, [107, 70, 103, 22, 58], ⟨129, true, (109289/1000000)⟩⟩, ⟨.polynomial 15, [61, 91, 104, 96, 83], ⟨139, true, (31271/200000)⟩⟩, ⟨.polynomial 124, [3, 26, 0, 90, 29], ⟨189, true, (233/1600)⟩⟩]
def state56 : List Endpoint := [⟨189, true, (233/1600)⟩, ⟨139, true, (31271/200000)⟩, ⟨129, true, (109289/1000000)⟩, ⟨57, true, (208787/1000000)⟩, ⟨138, true, (208827/500000)⟩, ⟨358, true, (58993/250000)⟩, ⟨236, true, (104869/1000000)⟩, ⟨56, true, (31931/125000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 125, [109, 53, 71, 102, 33], ⟨246, true, (80091/500000)⟩⟩, ⟨.polynomial 74, [109, 55, 72, 97, 77], ⟨16, true, (70107/500000)⟩⟩, ⟨.polynomial 99, [110, 13, 73, 68, 78], ⟨69, true, (32501/200000)⟩⟩, ⟨.polynomial 117, [111, 13, 108, 60, 53], ⟨368, true, (113197/500000)⟩⟩, ⟨.polynomial 117, [54, 81, 109, 61, 14], ⟨36, false, (28233/200000)⟩⟩, ⟨.polynomial 126, [4, 47, 106, 59, 80], ⟨126, true, (19749/200000)⟩⟩, ⟨.polynomial 127, [29, 103, 26, 109, 52], ⟨237, true, (236787/1000000)⟩⟩, ⟨.polynomial 100, [27, 43, 114, 62, 39], ⟨347, true, (109189/500000)⟩⟩]
def state57 : List Endpoint := [⟨347, true, (109189/500000)⟩, ⟨237, true, (236787/1000000)⟩, ⟨126, true, (19749/200000)⟩, ⟨36, false, (28233/200000)⟩, ⟨368, true, (113197/500000)⟩, ⟨69, true, (32501/200000)⟩, ⟨16, true, (70107/500000)⟩, ⟨246, true, (80091/500000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨347, true, (109189/500000)⟩, ⟨237, true, (236787/1000000)⟩, ⟨126, true, (19749/200000)⟩, ⟨36, false, (28233/200000)⟩, ⟨368, true, (113197/500000)⟩, ⟨69, true, (32501/200000)⟩, ⟨16, true, (70107/500000)⟩, ⟨189, true, (233/1600)⟩, ⟨139, true, (31271/200000)⟩, ⟨129, true, (109289/1000000)⟩, ⟨57, true, (208787/1000000)⟩, ⟨358, true, (58993/250000)⟩, ⟨236, true, (104869/1000000)⟩, ⟨56, true, (31931/125000)⟩, ⟨89, true, (416261/1000000)⟩, ⟨18, true, (374697/1000000)⟩, ⟨148, true, (60987/200000)⟩, ⟨127, true, (418723/1000000)⟩, ⟨125, true, (523251/1000000)⟩, ⟨58, true, (282531/500000)⟩, ⟨14, true, (89671/200000)⟩, ⟨38, true, (404143/1000000)⟩, ⟨37, true, (41921/100000)⟩, ⟨34, true, (134893/250000)⟩, ⟨24, true, (20623/50000)⟩, ⟨124, true, (90179/125000)⟩, ⟨67, true, (63959/500000)⟩, ⟨179, true, (2769/25000)⟩, ⟨378, false, (264317/1000000)⟩, ⟨367, false, (15843/62500)⟩, ⟨137, false, (417513/1000000)⟩, ⟨347, false, (300841/1000000)⟩, ⟨78, false, (4927/15625)⟩, ⟨37, false, (49331/100000)⟩, ⟨478, true, (23787/200000)⟩, ⟨17, true, (52471/200000)⟩, ⟨678, true, (86211/500000)⟩, ⟨169, true, (114223/1000000)⟩, ⟨356, false, (6867/15625)⟩, ⟨16, false, (29581/100000)⟩, ⟨46, false, (1871/8000)⟩, ⟨467, true, (60791/500000)⟩, ⟨378, true, (204323/1000000)⟩, ⟨138, false, (599381/1000000)⟩, ⟨356, true, (96073/250000)⟩, ⟨279, true, (420919/1000000)⟩, ⟨259, true, (102709/200000)⟩, ⟨235, true, (206349/500000)⟩, ⟨156, false, (16483/31250)⟩, ⟨368, false, (285929/1000000)⟩, ⟨268, false, (221437/1000000)⟩, ⟨134, false, (102413738979/125000000000)⟩, ⟨259, false, (333963/500000)⟩, ⟨125, false, (748974110301/1000000000000)⟩, ⟨249, false, (431799553443/500000000000)⟩, ⟨124, false, (212735644081/250000000000)⟩, ⟨58, false, (36359621853/50000000000)⟩, ⟨45, false, (6842700747/12500000000)⟩, ⟨38, false, (471928964157/1000000000000)⟩, ⟨35, false, (797989/1000000)⟩, ⟨28, false, (50929526051/125000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (635750838741/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (63148122121/100000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 17, 20, 21, 22, 24, 26, 27, 28, 30, 32, 33, 34, 35, 36, 37, 38, 39, 40, 43, 44, 46, 49, 50, 52, 57, 59, 61, 63, 64, 65, 66, 67, 68, 82, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.polynomial 101, [0, 62, 67, 41, 29], ⟨457, true, (31181/250000)⟩⟩, ⟨.polynomial 102, [68, 37, 43, 63, 30], ⟨578, true, (6911/50000)⟩⟩, ⟨.polynomial 19, [72, 77, 18, 80, 71, 8, 42], ⟨138, true, (10703/25000)⟩⟩, ⟨.polynomial 19, [73, 78, 19, 81, 72, 9, 46], ⟨46, true, (3341/20000)⟩⟩, ⟨.polynomial 75, [69, 26, 15, 81, 73, 14, 36], ⟨345, true, (254811/1000000)⟩⟩, ⟨.polynomial 76, [21, 27, 2, 82, 74, 40, 56], ⟨78, true, (234399/1000000)⟩⟩, ⟨.polynomial 128, [44, 66, 53, 81, 80, 27, 25], ⟨236, false, (182453/1000000)⟩⟩, ⟨.polynomial 21, [19, 1, 79, 28, 8, 82, 67], ⟨367, true, (206627/1000000)⟩⟩]
def state58 : List Endpoint := [⟨367, true, (206627/1000000)⟩, ⟨236, false, (182453/1000000)⟩, ⟨78, true, (234399/1000000)⟩, ⟨345, true, (254811/1000000)⟩, ⟨46, true, (3341/20000)⟩, ⟨138, true, (10703/25000)⟩, ⟨578, true, (6911/50000)⟩, ⟨457, true, (31181/250000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 129, [26, 83, 10, 27, 82, 23, 68], ⟨156, true, (341909/1000000)⟩⟩, ⟨.polynomial 22, [83, 23, 80, 28, 55, 84, 69], ⟨569, true, (341213/1000000)⟩⟩, ⟨.polynomial 23, [12, 4, 82, 25, 27, 85, 70], ⟨167, true, (237911/1000000)⟩⟩, ⟨.polynomial 24, [83, 25, 56, 86, 82, 5, 71], ⟨679, true, (122297/500000)⟩⟩, ⟨.polynomial 77, [78, 58, 49, 59, 20, 86, 65], ⟨369, true, (3653/25000)⟩⟩, ⟨.polynomial 118, [36, 85, 13, 92, 90, 25, 46], ⟨246, true, (8133/50000)⟩⟩, ⟨.polynomial 28, [75, 26, 56, 16, 11, 86, 64], ⟨137, true, (3937/12500)⟩⟩, ⟨.polynomial 28, [76, 27, 57, 17, 12, 87, 45], ⟨268, true, (33409/200000)⟩⟩]
def state59 : List Endpoint := [⟨268, true, (33409/200000)⟩, ⟨137, true, (3937/12500)⟩, ⟨246, true, (8133/50000)⟩, ⟨369, true, (3653/25000)⟩, ⟨679, true, (122297/500000)⟩, ⟨167, true, (237911/1000000)⟩, ⟨569, true, (341213/1000000)⟩, ⟨156, true, (341909/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 105, [2, 83, 57, 63, 88, 11, 54], ⟨247, true, (202511/1000000)⟩⟩, ⟨.polynomial 119, [54, 16, 7, 81, 80, 58, 65], ⟨479, true, (1697/15625)⟩⟩, ⟨.polynomial 120, [41, 79, 87, 53, 39, 82, 48], ⟨48, true, (268649/1000000)⟩⟩, ⟨.polynomial 107, [43, 46, 39, 64, 99, 1, 74], ⟨79, true, (57467/200000)⟩⟩, ⟨.polynomial 130, [53, 97, 51], ⟨34, false, (701151/1000000)⟩⟩, ⟨.polynomial 37, [99, 34, 65], ⟨35, true, (36637/50000)⟩⟩, ⟨.polynomial 38, [100, 28, 88], ⟨13, true, (163107/500000)⟩⟩, ⟨.polynomial 39, [101, 49, 15], ⟨37, true, (85509/200000)⟩⟩]
def state60 : List Endpoint := [⟨37, true, (85509/200000)⟩, ⟨13, true, (163107/500000)⟩, ⟨35, true, (36637/50000)⟩, ⟨34, false, (701151/1000000)⟩, ⟨79, true, (57467/200000)⟩, ⟨48, true, (268649/1000000)⟩, ⟨479, true, (1697/15625)⟩, ⟨247, true, (202511/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 40, [102, 99, 28], ⟨38, true, (206197/500000)⟩⟩, ⟨.polynomial 109, [103, 30, 12], ⟨39, true, (3213/8000)⟩⟩, ⟨.polynomial 82, [103, 36, 25], ⟨45, true, (426511/1000000)⟩⟩, ⟨.polynomial 131, [104, 7, 9], ⟨49, true, (488943/1000000)⟩⟩, ⟨.polynomial 132, [41, 67, 76], ⟨15, false, (283909/500000)⟩⟩, ⟨.polynomial 83, [39, 23, 27], ⟨58, true, (290703/500000)⟩⟩, ⟨.polynomial 42, [23, 104, 68], ⟨235, false, (528941/1000000)⟩⟩, ⟨.polynomial 43, [32, 104, 98], ⟨235, true, (422787/1000000)⟩⟩]
def state61 : List Endpoint := [⟨235, true, (422787/1000000)⟩, ⟨235, false, (528941/1000000)⟩, ⟨58, true, (290703/500000)⟩, ⟨15, false, (283909/500000)⟩, ⟨49, true, (488943/1000000)⟩, ⟨45, true, (426511/1000000)⟩, ⟨39, true, (3213/8000)⟩, ⟨38, true, (206197/500000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨235, true, (422787/1000000)⟩, ⟨235, false, (528941/1000000)⟩, ⟨58, true, (290703/500000)⟩, ⟨15, false, (283909/500000)⟩, ⟨49, true, (488943/1000000)⟩, ⟨45, true, (426511/1000000)⟩, ⟨39, true, (3213/8000)⟩, ⟨38, true, (206197/500000)⟩, ⟨37, true, (85509/200000)⟩, ⟨13, true, (163107/500000)⟩, ⟨35, true, (36637/50000)⟩, ⟨34, false, (701151/1000000)⟩, ⟨48, true, (268649/1000000)⟩, ⟨479, true, (1697/15625)⟩, ⟨247, true, (202511/1000000)⟩, ⟨268, true, (33409/200000)⟩, ⟨137, true, (3937/12500)⟩, ⟨369, true, (3653/25000)⟩, ⟨679, true, (122297/500000)⟩, ⟨167, true, (237911/1000000)⟩, ⟨569, true, (341213/1000000)⟩, ⟨156, true, (341909/1000000)⟩, ⟨367, true, (206627/1000000)⟩, ⟨78, true, (234399/1000000)⟩, ⟨345, true, (254811/1000000)⟩, ⟨46, true, (3341/20000)⟩, ⟨578, true, (6911/50000)⟩, ⟨457, true, (31181/250000)⟩, ⟨126, true, (19749/200000)⟩, ⟨36, false, (28233/200000)⟩, ⟨189, true, (233/1600)⟩, ⟨139, true, (31271/200000)⟩, ⟨129, true, (109289/1000000)⟩, ⟨57, true, (208787/1000000)⟩, ⟨358, true, (58993/250000)⟩, ⟨236, true, (104869/1000000)⟩, ⟨56, true, (31931/125000)⟩, ⟨148, true, (60987/200000)⟩, ⟨14, true, (89671/200000)⟩, ⟨124, true, (90179/125000)⟩, ⟨378, false, (264317/1000000)⟩, ⟨137, false, (417513/1000000)⟩, ⟨37, false, (49331/100000)⟩, ⟨478, true, (23787/200000)⟩, ⟨17, true, (52471/200000)⟩, ⟨678, true, (86211/500000)⟩, ⟨368, false, (285929/1000000)⟩, ⟨134, false, (102413738979/125000000000)⟩, ⟨259, false, (333963/500000)⟩, ⟨249, false, (431799553443/500000000000)⟩, ⟨124, false, (212735644081/250000000000)⟩, ⟨58, false, (36359621853/50000000000)⟩, ⟨45, false, (6842700747/12500000000)⟩, ⟨38, false, (471928964157/1000000000000)⟩, ⟨35, false, (797989/1000000)⟩, ⟨28, false, (50929526051/125000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (635750838741/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (63148122121/100000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 26, 27, 28, 30, 31, 34, 35, 39, 40, 41, 42, 43, 44, 45, 48, 52, 57, 60, 62, 65, 66, 67, 68, 81, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.polynomial 84, [35, 66, 17], ⟨239, true, (343989/1000000)⟩⟩, ⟨.polynomial 85, [51, 15, 60], ⟨127, false, (69429/125000)⟩⟩, ⟨.polynomial 133, [71, 30, 23], ⟨125, true, (266827/500000)⟩⟩, ⟨.polynomial 45, [72, 69, 23], ⟨259, true, (527213/1000000)⟩⟩, ⟨.polynomial 47, [32, 71, 23], ⟨127, true, (53707/125000)⟩⟩, ⟨.polynomial 48, [72, 71, 23], ⟨279, true, (215297/500000)⟩⟩, ⟨.polynomial 49, [68, 28, 63], ⟨356, true, (392627/1000000)⟩⟩, ⟨.polynomial 86, [48, 47, 63], ⟨138, false, (58883/100000)⟩⟩]
def state62 : List Endpoint := [⟨138, false, (58883/100000)⟩, ⟨356, true, (392627/1000000)⟩, ⟨279, true, (215297/500000)⟩, ⟨127, true, (53707/125000)⟩, ⟨259, true, (527213/1000000)⟩, ⟨125, true, (266827/500000)⟩, ⟨127, false, (69429/125000)⟩, ⟨239, true, (343989/1000000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 51, [65, 34, 53], ⟨568, true, (201821/500000)⟩⟩, ⟨.polynomial 89, [16, 51], ⟨378, true, (213529/1000000)⟩⟩, ⟨.polynomial 91, [34], ⟨135, false, (745189/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [66, 26, 81, 85, 49, 50, 48], ⟨146, true, (114701/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [67, 27, 82, 86, 84, 26, 55], ⟨467, true, (30979/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [68, 28, 83, 87, 57, 8, 69], ⟨167, true, (239277/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,4, false⟩, [68, 7, 50, 87, 25, 19], ⟨46, false, (899/4000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,5, false⟩, [69, 8, 51, 88, 69], ⟨56, false, (156181/500000)⟩⟩]
def state63 : List Endpoint := [⟨56, false, (156181/500000)⟩, ⟨46, false, (899/4000)⟩, ⟨167, true, (239277/1000000)⟩, ⟨467, true, (30979/250000)⟩, ⟨146, true, (114701/250000)⟩, ⟨135, false, (745189/1000000)⟩, ⟨378, true, (213529/1000000)⟩, ⟨568, true, (201821/500000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 3,8, false⟩, [70, 9, 52, 89, 23, 50], ⟨368, true, (230407/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [71, 10, 53, 90, 29, 81, 77], ⟨468, true, (89711/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,5, false⟩, [72, 80, 51, 26, 72], ⟨57, false, (69361/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 2,3, false⟩, [73, 81, 52, 27, 95, 19], ⟨237, true, (118679/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [73, 3, 90, 93, 30, 22], ⟨56, true, (25897/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,7, true⟩, [74, 4, 91, 94, 29, 44], ⟨67, true, (26089/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,4, true⟩, [75, 5, 92, 95, 33, 86], ⟨346, false, (203241/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [76, 6, 93, 96, 77, 57], ⟨356, false, (436979/1000000)⟩⟩]
def state64 : List Endpoint := [⟨356, false, (436979/1000000)⟩, ⟨346, false, (203241/500000)⟩, ⟨67, true, (26089/200000)⟩, ⟨56, true, (25897/100000)⟩, ⟨237, true, (118679/500000)⟩, ⟨57, false, (69361/250000)⟩, ⟨468, true, (89711/500000)⟩, ⟨368, true, (230407/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [77, 7, 94, 97, 95, 55, 54], ⟨169, true, (23171/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [77, 52, 58, 97, 95, 7, 16], ⟨678, true, (11171/62500)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,1, false⟩, [27, 88, 94, 6, 23, 89], ⟨157, true, (25701/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,9, false⟩, [77, 86, 22, 41, 76, 59], ⟨279, false, (134421/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [77, 41, 22, 42, 103, 66, 99], ⟨17, true, (270181/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,9, true⟩, [78, 42, 23, 43, 78], ⟨479, false, (46099/200000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,3, false⟩, [78, 50, 96, 99, 30, 29], ⟨236, true, (106763/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 4,9, true⟩, [3, 49, 97, 98, 80, 1], ⟨469, false, (151181/250000)⟩⟩]
def state65 : List Endpoint := [⟨469, false, (151181/250000)⟩, ⟨236, true, (106763/1000000)⟩, ⟨479, false, (46099/200000)⟩, ⟨17, true, (270181/1000000)⟩, ⟨279, false, (134421/250000)⟩, ⟨157, true, (25701/125000)⟩, ⟨678, true, (11171/62500)⟩, ⟨169, true, (23171/200000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨469, false, (151181/250000)⟩, ⟨236, true, (106763/1000000)⟩, ⟨17, true, (270181/1000000)⟩, ⟨157, true, (25701/125000)⟩, ⟨678, true, (11171/62500)⟩, ⟨169, true, (23171/200000)⟩, ⟨356, false, (436979/1000000)⟩, ⟨346, false, (203241/500000)⟩, ⟨67, true, (26089/200000)⟩, ⟨56, true, (25897/100000)⟩, ⟨237, true, (118679/500000)⟩, ⟨57, false, (69361/250000)⟩, ⟨368, true, (230407/1000000)⟩, ⟨56, false, (156181/500000)⟩, ⟨46, false, (899/4000)⟩, ⟨167, true, (239277/1000000)⟩, ⟨467, true, (30979/250000)⟩, ⟨146, true, (114701/250000)⟩, ⟨135, false, (745189/1000000)⟩, ⟨378, true, (213529/1000000)⟩, ⟨138, false, (58883/100000)⟩, ⟨356, true, (392627/1000000)⟩, ⟨279, true, (215297/500000)⟩, ⟨259, true, (527213/1000000)⟩, ⟨127, false, (69429/125000)⟩, ⟨15, false, (283909/500000)⟩, ⟨49, true, (488943/1000000)⟩, ⟨39, true, (3213/8000)⟩, ⟨38, true, (206197/500000)⟩, ⟨13, true, (163107/500000)⟩, ⟨35, true, (36637/50000)⟩, ⟨34, false, (701151/1000000)⟩, ⟨48, true, (268649/1000000)⟩, ⟨137, true, (3937/12500)⟩, ⟨369, true, (3653/25000)⟩, ⟨367, true, (206627/1000000)⟩, ⟨78, true, (234399/1000000)⟩, ⟨345, true, (254811/1000000)⟩, ⟨46, true, (3341/20000)⟩, ⟨578, true, (6911/50000)⟩, ⟨126, true, (19749/200000)⟩, ⟨36, false, (28233/200000)⟩, ⟨139, true, (31271/200000)⟩, ⟨148, true, (60987/200000)⟩, ⟨368, false, (285929/1000000)⟩, ⟨134, false, (102413738979/125000000000)⟩, ⟨259, false, (333963/500000)⟩, ⟨249, false, (431799553443/500000000000)⟩, ⟨58, false, (36359621853/50000000000)⟩, ⟨38, false, (471928964157/1000000000000)⟩, ⟨35, false, (797989/1000000)⟩, ⟨28, false, (50929526051/125000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (635750838741/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (63148122121/100000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked66 : references state65 [0, 1, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 28, 30, 35, 36, 38, 39, 41, 42, 43, 44, 48, 49, 54, 55, 56, 57, 58, 60, 61, 63, 69, 78, 79, 80, 81, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [18, 3, 33, 58, 60, 56, 43], ⟨478, true, (119449/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,3, true⟩, [7, 54, 36, 59, 51, 42], ⟨37, false, (488369/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [8, 55, 37, 60, 32, 11], ⟨57, true, (10553/50000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,6, true⟩, [9, 56, 38, 61, 72, 16], ⟨67, false, (159613/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [10, 57, 39, 62, 32, 52, 70], ⟨78, false, (310103/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,1, false⟩, [11, 58, 40, 63, 23, 62], ⟨137, false, (408207/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,6, false⟩, [12, 59, 41, 64, 12], ⟨367, false, (250979/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 1,9, true⟩, [13, 60, 42, 65, 49, 61, 12], ⟨179, true, (111347/1000000)⟩⟩]
def state66 : List Endpoint := [⟨179, true, (111347/1000000)⟩, ⟨367, false, (250979/1000000)⟩, ⟨137, false, (408207/1000000)⟩, ⟨78, false, (310103/1000000)⟩, ⟨67, false, (159613/1000000)⟩, ⟨57, true, (10553/50000)⟩, ⟨37, false, (488369/1000000)⟩, ⟨478, true, (119449/1000000)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 57, [78, 16, 71], ⟨27, true, (63289/200000)⟩⟩, ⟨.polynomial 122, [78, 18, 30], ⟨35, true, (744597/1000000)⟩⟩, ⟨.polynomial 111, [79, 18, 45], ⟨37, true, (53759/125000)⟩⟩, ⟨.polynomial 1, [80, 77, 23], ⟨38, true, (416407/1000000)⟩⟩, ⟨.polynomial 2, [80, 14, 67], ⟨14, true, (456181/1000000)⟩⟩, ⟨.polynomial 93, [10, 49, 52], ⟨58, true, (583679/1000000)⟩⟩, ⟨.polynomial 3, [24, 78, 72], ⟨235, true, (211679/500000)⟩⟩, ⟨.polynomial 94, [16, 77, 49], ⟨239, true, (345883/1000000)⟩⟩]
def state67 : List Endpoint := [⟨239, true, (345883/1000000)⟩, ⟨235, true, (211679/500000)⟩, ⟨58, true, (583679/1000000)⟩, ⟨14, true, (456181/1000000)⟩, ⟨38, true, (416407/1000000)⟩, ⟨37, true, (53759/125000)⟩, ⟨35, true, (744597/1000000)⟩, ⟨27, true, (63289/200000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 5, [56, 79, 31], ⟨127, true, (215511/500000)⟩⟩, ⟨.polynomial 64, [72, 16, 69], ⟨148, true, (305449/1000000)⟩⟩, ⟨.polynomial 65, [71, 57, 22], ⟨568, true, (102489/250000)⟩⟩, ⟨.polynomial 66, [48, 51, 7, 6, 50], ⟨18, true, (395911/1000000)⟩⟩, ⟨.polynomial 114, [8, 46, 47, 52, 51], ⟨89, true, (222131/500000)⟩⟩, ⟨.polynomial 7, [11, 87, 90, 7, 70], ⟨56, true, (130877/500000)⟩⟩, ⟨.polynomial 134, [91, 58, 11, 88, 71], ⟨67, true, (130943/1000000)⟩⟩, ⟨.polynomial 97, [8, 85, 7, 88, 69], ⟨236, true, (53553/500000)⟩⟩]
def state68 : List Endpoint := [⟨236, true, (53553/500000)⟩, ⟨67, true, (130943/1000000)⟩, ⟨56, true, (130877/500000)⟩, ⟨89, true, (222131/500000)⟩, ⟨18, true, (395911/1000000)⟩, ⟨568, true, (102489/250000)⟩, ⟨148, true, (305449/1000000)⟩, ⟨127, true, (215511/500000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 71, [14, 77, 2, 82, 30], ⟨57, true, (6693/31250)⟩⟩, ⟨.polynomial 15, [54, 79, 92, 84, 50], ⟨139, true, (31511/200000)⟩⟩, ⟨.polynomial 125, [96, 42, 64, 89, 22], ⟨246, true, (84767/500000)⟩⟩, ⟨.polynomial 74, [96, 44, 65, 84, 34], ⟨16, true, (14319/100000)⟩⟩, ⟨.polynomial 117, [97, 9, 94, 49, 41], ⟨368, true, (119477/500000)⟩⟩, ⟨.polynomial 126, [2, 34, 91, 46, 29], ⟨126, true, (51519/500000)⟩⟩, ⟨.polynomial 127, [21, 88, 19, 94, 41], ⟨237, true, (125117/500000)⟩⟩, ⟨.polynomial 100, [20, 30, 99, 50, 26], ⟨347, true, (229697/1000000)⟩⟩]
def state69 : List Endpoint := [⟨347, true, (229697/1000000)⟩, ⟨237, true, (125117/500000)⟩, ⟨126, true, (51519/500000)⟩, ⟨368, true, (119477/500000)⟩, ⟨16, true, (14319/100000)⟩, ⟨246, true, (84767/500000)⟩, ⟨139, true, (31511/200000)⟩, ⟨57, true, (6693/31250)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def kept70 : List Endpoint := [⟨347, true, (229697/1000000)⟩, ⟨237, true, (125117/500000)⟩, ⟨126, true, (51519/500000)⟩, ⟨368, true, (119477/500000)⟩, ⟨16, true, (14319/100000)⟩, ⟨139, true, (31511/200000)⟩, ⟨57, true, (6693/31250)⟩, ⟨236, true, (53553/500000)⟩, ⟨67, true, (130943/1000000)⟩, ⟨56, true, (130877/500000)⟩, ⟨89, true, (222131/500000)⟩, ⟨18, true, (395911/1000000)⟩, ⟨148, true, (305449/1000000)⟩, ⟨127, true, (215511/500000)⟩, ⟨235, true, (211679/500000)⟩, ⟨58, true, (583679/1000000)⟩, ⟨14, true, (456181/1000000)⟩, ⟨38, true, (416407/1000000)⟩, ⟨37, true, (53759/125000)⟩, ⟨179, true, (111347/1000000)⟩, ⟨367, false, (250979/1000000)⟩, ⟨137, false, (408207/1000000)⟩, ⟨78, false, (310103/1000000)⟩, ⟨37, false, (488369/1000000)⟩, ⟨478, true, (119449/1000000)⟩, ⟨17, true, (270181/1000000)⟩, ⟨678, true, (11171/62500)⟩, ⟨169, true, (23171/200000)⟩, ⟨356, false, (436979/1000000)⟩, ⟨46, false, (899/4000)⟩, ⟨467, true, (30979/250000)⟩, ⟨378, true, (213529/1000000)⟩, ⟨138, false, (58883/100000)⟩, ⟨356, true, (392627/1000000)⟩, ⟨279, true, (215297/500000)⟩, ⟨259, true, (527213/1000000)⟩, ⟨127, false, (69429/125000)⟩, ⟨345, true, (254811/1000000)⟩, ⟨368, false, (285929/1000000)⟩, ⟨134, false, (102413738979/125000000000)⟩, ⟨259, false, (333963/500000)⟩, ⟨249, false, (431799553443/500000000000)⟩, ⟨38, false, (471928964157/1000000000000)⟩, ⟨35, false, (797989/1000000)⟩, ⟨28, false, (50929526051/125000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (63148122121/100000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked70 : references state69 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 14, 15, 17, 18, 19, 20, 21, 24, 25, 26, 27, 30, 31, 34, 36, 37, 38, 46, 48, 51, 52, 53, 54, 55, 56, 69, 76, 77, 78, 79, 81, 82, 83, 84, 85, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept70 := by decide +kernel

def steps70 : List Step := [⟨.polynomial 135, [1, 30, 54, 0, 20], ⟨247, true, (104331/500000)⟩⟩, ⟨.polynomial 136, [0, 20, 35, 48, 37], ⟨479, true, (113927/1000000)⟩⟩, ⟨.polynomial 102, [52, 28, 33, 48, 22], ⟨578, true, (145353/1000000)⟩⟩, ⟨.polynomial 137, [20, 15, 14, 54, 35], ⟨48, true, (34817/125000)⟩⟩, ⟨.polynomial 138, [41, 61, 52, 64, 55, 13, 33], ⟨358, true, (252233/1000000)⟩⟩, ⟨.polynomial 19, [57, 62, 17, 65, 56, 9, 34], ⟨138, true, (223473/500000)⟩⟩, ⟨.polynomial 75, [54, 24, 1, 65, 57, 12, 28], ⟨345, true, (134427/500000)⟩⟩, ⟨.polynomial 76, [19, 25, 1, 66, 58, 32, 46], ⟨78, true, (241737/1000000)⟩⟩]
def state70 : List Endpoint := [⟨78, true, (241737/1000000)⟩, ⟨345, true, (134427/500000)⟩, ⟨138, true, (223473/500000)⟩, ⟨358, true, (252233/1000000)⟩, ⟨48, true, (34817/125000)⟩, ⟨578, true, (145353/1000000)⟩, ⟨479, true, (113927/1000000)⟩, ⟨247, true, (104331/500000)⟩] ++ kept70
theorem checked70 : replayWithCorners facts clauses kept70 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 21, [28, 52, 62, 25, 9, 65, 0], ⟨236, false, (83273/500000)⟩⟩, ⟨.polynomial 21, [16, 1, 63, 26, 10, 66, 53], ⟨367, true, (6741/31250)⟩⟩, ⟨.polynomial 22, [66, 20, 63, 25, 45, 67, 54], ⟨569, true, (177487/500000)⟩⟩, ⟨.polynomial 23, [13, 3, 65, 22, 24, 68, 55], ⟨167, true, (124943/500000)⟩⟩, ⟨.polynomial 24, [66, 22, 46, 69, 65, 4, 56], ⟨679, true, (254869/1000000)⟩⟩, ⟨.polynomial 78, [44, 74, 5, 20, 30, 67, 36], ⟨268, true, (86487/500000)⟩⟩, ⟨.polynomial 139, [73, 0, 38, 75, 10, 68, 36], ⟨246, true, (17123/100000)⟩⟩, ⟨.polynomial 28, [60, 22, 46, 17, 9, 69, 36], ⟨268, true, (1441/8000)⟩⟩]
def state71 : List Endpoint := [⟨268, true, (1441/8000)⟩, ⟨246, true, (17123/100000)⟩, ⟨268, true, (86487/500000)⟩, ⟨679, true, (254869/1000000)⟩, ⟨167, true, (124943/500000)⟩, ⟨569, true, (177487/500000)⟩, ⟨367, true, (6741/31250)⟩, ⟨236, false, (83273/500000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 140, [65, 50, 43, 17, 21, 70, 52], ⟨369, true, (150673/1000000)⟩⟩, ⟨.polynomial 105, [2, 67, 47, 31, 71, 10, 45], ⟨247, true, (106857/500000)⟩⟩, ⟨.polynomial 37, [78, 27, 51], ⟨35, true, (747381/1000000)⟩⟩, ⟨.polynomial 39, [79, 27, 9], ⟨37, true, (87931/200000)⟩⟩, ⟨.polynomial 40, [80, 77, 23], ⟨38, true, (212477/500000)⟩⟩, ⟨.polynomial 83, [27, 13, 18], ⟨58, true, (300633/500000)⟩⟩, ⟨.polynomial 42, [13, 78, 50], ⟨235, false, (20421/40000)⟩⟩, ⟨.polynomial 43, [24, 78, 73], ⟨235, true, (218117/500000)⟩⟩]
def state72 : List Endpoint := [⟨235, true, (218117/500000)⟩, ⟨235, false, (20421/40000)⟩, ⟨58, true, (300633/500000)⟩, ⟨38, true, (212477/500000)⟩, ⟨37, true, (87931/200000)⟩, ⟨35, true, (747381/1000000)⟩, ⟨247, true, (106857/500000)⟩, ⟨369, true, (150673/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def kept73 : List Endpoint := [⟨235, true, (218117/500000)⟩, ⟨235, false, (20421/40000)⟩, ⟨58, true, (300633/500000)⟩, ⟨38, true, (212477/500000)⟩, ⟨37, true, (87931/200000)⟩, ⟨35, true, (747381/1000000)⟩, ⟨247, true, (106857/500000)⟩, ⟨369, true, (150673/1000000)⟩, ⟨268, true, (1441/8000)⟩, ⟨679, true, (254869/1000000)⟩, ⟨167, true, (124943/500000)⟩, ⟨569, true, (177487/500000)⟩, ⟨367, true, (6741/31250)⟩, ⟨78, true, (241737/1000000)⟩, ⟨345, true, (134427/500000)⟩, ⟨358, true, (252233/1000000)⟩, ⟨479, true, (113927/1000000)⟩, ⟨126, true, (51519/500000)⟩, ⟨57, true, (6693/31250)⟩, ⟨236, true, (53553/500000)⟩, ⟨56, true, (130877/500000)⟩, ⟨14, true, (456181/1000000)⟩, ⟨37, false, (488369/1000000)⟩, ⟨17, true, (270181/1000000)⟩, ⟨368, false, (285929/1000000)⟩, ⟨259, false, (333963/500000)⟩, ⟨249, false, (431799553443/500000000000)⟩, ⟨38, false, (471928964157/1000000000000)⟩, ⟨35, false, (797989/1000000)⟩, ⟨28, false, (50929526051/125000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked73 : references state72 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 16, 17, 19, 22, 26, 30, 31, 33, 40, 47, 49, 62, 64, 65, 66, 67, 68, 69, 70, 73, 74, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87] = some kept73 := by decide +kernel

def steps73 : List Step := [⟨.polynomial 84, [19, 34, 7], ⟨239, true, (350779/1000000)⟩⟩, ⟨.polynomial 47, [18, 36, 11], ⟨127, true, (111481/250000)⟩⟩, ⟨.polynomial 48, [37, 36, 11], ⟨279, true, (440869/1000000)⟩⟩, ⟨.polynomial 49, [36, 15, 34], ⟨356, true, (25107/62500)⟩⟩, ⟨.polynomial 89, [7, 26], ⟨378, true, (44417/200000)⟩⟩, ⟨.polynomial 91, [19], ⟨135, false, (365573/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [35, 14, 44, 47, 29, 4, 36], ⟨167, true, (251887/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,8, false⟩, [35, 3, 27, 47, 10, 22], ⟨368, true, (6083/25000)⟩⟩]
def state73 : List Endpoint := [⟨368, true, (6083/25000)⟩, ⟨167, true, (251887/1000000)⟩, ⟨135, false, (365573/500000)⟩, ⟨378, true, (44417/200000)⟩, ⟨356, true, (25107/62500)⟩, ⟨279, true, (440869/1000000)⟩, ⟨127, true, (111481/250000)⟩, ⟨239, true, (350779/1000000)⟩] ++ kept73
theorem checked73 : replayWithCorners facts clauses kept73 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 0,5, false⟩, [36, 41, 26, 12, 36], ⟨57, false, (132667/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 2,3, false⟩, [37, 42, 27, 13, 52, 9], ⟨237, true, (251183/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [37, 2, 48, 50, 15, 12], ⟨56, true, (265769/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,7, true⟩, [38, 3, 49, 51, 15, 24], ⟨67, true, (134277/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [39, 4, 50, 52, 40, 27], ⟨356, false, (216887/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [39, 29, 10, 19, 55, 34, 52], ⟨17, true, (69601/250000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,3, false⟩, [39, 25, 48, 51, 14, 13], ⟨236, true, (109581/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,1, false⟩, [2, 46, 27, 48, 9, 47], ⟨137, false, (6214/15625)⟩⟩]
def state74 : List Endpoint := [⟨137, false, (6214/15625)⟩, ⟨236, true, (109581/1000000)⟩, ⟨17, true, (69601/250000)⟩, ⟨356, false, (216887/500000)⟩, ⟨67, true, (134277/1000000)⟩, ⟨56, true, (265769/1000000)⟩, ⟨237, true, (251183/1000000)⟩, ⟨57, false, (132667/500000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 3,6, false⟩, [3, 47, 28, 49, 3], ⟨367, false, (123887/500000)⟩⟩, ⟨.polynomial 141, [58, 6, 54], ⟨25, true, (451769/1000000)⟩⟩, ⟨.polynomial 57, [59, 6, 53], ⟨27, true, (320277/1000000)⟩⟩, ⟨.polynomial 122, [59, 8, 15], ⟨35, true, (760481/1000000)⟩⟩, ⟨.polynomial 111, [60, 8, 32], ⟨37, true, (442989/1000000)⟩⟩, ⟨.polynomial 1, [61, 59, 13], ⟨38, true, (10733/25000)⟩⟩, ⟨.polynomial 3, [12, 58, 55], ⟨235, true, (437183/1000000)⟩⟩, ⟨.polynomial 94, [8, 57, 30], ⟨239, true, (176627/500000)⟩⟩]
def state75 : List Endpoint := [⟨239, true, (176627/500000)⟩, ⟨235, true, (437183/1000000)⟩, ⟨38, true, (10733/25000)⟩, ⟨37, true, (442989/1000000)⟩, ⟨35, true, (760481/1000000)⟩, ⟨27, true, (320277/1000000)⟩, ⟨25, true, (451769/1000000)⟩, ⟨367, false, (123887/500000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def kept76 : List Endpoint := [⟨239, true, (176627/500000)⟩, ⟨235, true, (437183/1000000)⟩, ⟨38, true, (10733/25000)⟩, ⟨37, true, (442989/1000000)⟩, ⟨35, true, (760481/1000000)⟩, ⟨27, true, (320277/1000000)⟩, ⟨25, true, (451769/1000000)⟩, ⟨367, false, (123887/500000)⟩, ⟨137, false, (6214/15625)⟩, ⟨17, true, (69601/250000)⟩, ⟨356, false, (216887/500000)⟩, ⟨57, false, (132667/500000)⟩, ⟨167, true, (251887/1000000)⟩, ⟨378, true, (44417/200000)⟩, ⟨235, false, (20421/40000)⟩, ⟨78, true, (241737/1000000)⟩, ⟨126, true, (51519/500000)⟩, ⟨368, false, (285929/1000000)⟩, ⟨259, false, (333963/500000)⟩, ⟨38, false, (471928964157/1000000000000)⟩, ⟨35, false, (797989/1000000)⟩, ⟨28, false, (50929526051/125000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩]
theorem retainChecked76 : references state75 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 15, 17, 19, 25, 37, 41, 48, 49, 51, 52, 53, 54, 57, 58, 59, 60, 61, 62, 64] = some kept76 := by decide +kernel

def steps76 : List Step := [⟨.polynomial 5, [16, 25, 12], ⟨127, true, (17917/40000)⟩⟩, ⟨.polynomial 134, [30, 16, 4, 29, 20], ⟨67, true, (67467/500000)⟩⟩, ⟨.polynomial 97, [3, 26, 2, 29, 20], ⟨236, true, (55029/500000)⟩⟩, ⟨.polynomial 142, [9, 26, 7, 29, 17], ⟨57, true, (22083/100000)⟩⟩, ⟨.polynomial 127, [9, 27, 7, 30, 15], ⟨237, true, (10701/40000)⟩⟩, ⟨.polynomial 143, [8, 27, 14, 18, 13], ⟨78, true, (12953/50000)⟩⟩, ⟨.polynomial 144, [1, 28, 5, 19, 14], ⟨278, true, (156347/500000)⟩⟩, ⟨.polynomial 21, [14, 28, 32, 9, 2, 35, 1], ⟨236, false, (69763/500000)⟩⟩]
def state76 : List Endpoint := [⟨236, false, (69763/500000)⟩, ⟨278, true, (156347/500000)⟩, ⟨78, true, (12953/50000)⟩, ⟨237, true, (10701/40000)⟩, ⟨57, true, (22083/100000)⟩, ⟨236, true, (55029/500000)⟩, ⟨67, true, (67467/500000)⟩, ⟨127, true, (17917/40000)⟩] ++ kept76
theorem checked76 : replayWithCorners facts clauses kept76 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 21, [5, 2, 33, 10, 3, 36, 29], ⟨367, true, (229037/1000000)⟩⟩, ⟨.polynomial 145, [38, 2, 37, 4, 11, 34, 26], ⟨27, true, (164179/500000)⟩⟩, ⟨.polynomial 39, [39, 8, 1], ⟨37, true, (456971/1000000)⟩⟩, ⟨.polynomial 42, [3, 38, 21], ⟨235, false, (4803/10000)⟩⟩, ⟨.polynomial 43, [0, 38, 35], ⟨237, false, (2943/10000)⟩⟩]
def state77 : List Endpoint := [⟨237, false, (2943/10000)⟩, ⟨235, false, (4803/10000)⟩, ⟨37, true, (456971/1000000)⟩, ⟨27, true, (164179/500000)⟩, ⟨367, true, (229037/1000000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def zeroSources : List Endpoint := [⟨35, false, (797989/1000000)⟩, ⟨357, true, (93/1000)⟩, ⟨57, true, (22083/100000)⟩, ⟨37, true, (456971/1000000)⟩, ⟨27, true, (164179/500000)⟩, ⟨237, false, (2943/10000)⟩, ⟨257, true, (93/1000)⟩]
def zeroTest : BaryTest := ⟨(0,3,5),7,2,7,false⟩
theorem zeroChecked : zeroTest.upperAt facts (scalarBox zeroSources) = some (-109749/1994972500) := by decide +kernel

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : False := by
  have hs := signs_hold p hc hbox hEHQ hACP hAEP hAPR hBHP hBPS hCFQ hCQS hHQR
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
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hkept15 := retain_endpoints hstate14 retainChecked15
  have hstate15 := replayWithCorners_sound hs hx hr hkept15 checked15
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hkept19 := retain_endpoints hstate18 retainChecked19
  have hstate19 := replayWithCorners_sound hs hx hr hkept19 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hkept24 := retain_endpoints hstate23 retainChecked24
  have hstate24 := replayWithCorners_sound hs hx hr hkept24 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hkept28 := retain_endpoints hstate27 retainChecked28
  have hstate28 := replayWithCorners_sound hs hx hr hkept28 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hkept33 := retain_endpoints hstate32 retainChecked33
  have hstate33 := replayWithCorners_sound hs hx hr hkept33 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hkept38 := retain_endpoints hstate37 retainChecked38
  have hstate38 := replayWithCorners_sound hs hx hr hkept38 checked38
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
  have hkept54 := retain_endpoints hstate53 retainChecked54
  have hstate54 := replayWithCorners_sound hs hx hr hkept54 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hkept58 := retain_endpoints hstate57 retainChecked58
  have hstate58 := replayWithCorners_sound hs hx hr hkept58 checked58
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
  have hkept70 := retain_endpoints hstate69 retainChecked70
  have hstate70 := replayWithCorners_sound hs hx hr hkept70 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hkept73 := retain_endpoints hstate72 retainChecked73
  have hstate73 := replayWithCorners_sound hs hx hr hkept73 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hkept76 := retain_endpoints hstate75 retainChecked76
  have hstate76 := replayWithCorners_sound hs hx hr hkept76 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hzero : ∀ e ∈ zeroSources, e.Holds (areaVars W) := by
    simp only [zeroSources,List.forall_mem_cons]
    exact ⟨hstate77 (⟨35, false, (797989/1000000)⟩) (by decide +kernel), hstate77 (⟨357, true, (93/1000)⟩) (by decide +kernel), hstate77 (⟨57, true, (22083/100000)⟩) (by decide +kernel), hstate77 (⟨37, true, (456971/1000000)⟩) (by decide +kernel), hstate77 (⟨27, true, (164179/500000)⟩) (by decide +kernel), hstate77 (⟨237, false, (2943/10000)⟩) (by decide +kernel), hstate77 (⟨257, true, (93/1000)⟩) (by decide +kernel), List.forall_mem_nil _⟩
  have hh := zeroTest.upperAt_sound hs (scalarBox_sound hx hzero) zeroChecked
  norm_num [zeroTest,BaryTest.target,sgArea,Bracket.eval,sarea_self₂₃] at hh


end Stage1

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : False := by
  have hbox := BoundsRppmpmppp.bounds_hold p hc  hEHQ hACP hAEP hAPR hBHP hBPS hCFQ hCQS
  have hbox := Stage0.phaseOne_box p hc hbox hEHQ hACP hAEP hAPR hBHP hBPS hCFQ hCQS hHQR
  exact Stage1.excluded p hc hbox hEHQ hACP hAEP hAPR hBHP hBPS hCFQ hCQS hHQR

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionGood.Rppmpmpppm
