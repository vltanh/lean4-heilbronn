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

/-! The scalar contradiction of the AB/EF route Rppmpmpppp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionGood.Rppmpmpppp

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

def facts : List SFact := [Bracket.fact (0,8,7) true, Bracket.fact (2,5,6) true, Bracket.fact (2,5,7) false, Bracket.fact (0,4,7) true, Bracket.fact (7,9,4) false, Bracket.fact (7,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (6,8,2) false, Bracket.fact (6,8,9) true, Bracket.fact (1,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,7,9) true, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) true] ++ base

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
    (hHQR : OrientHolds true (Bracket.eval W (1,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) true :: Bracket.fact (1,7,8) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) true hHQR, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb17 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (7,9,8) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (6,8,2) false) :: tb13
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨3, .central true, .hull 3, .hull 4, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht13 (by rfl)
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
  have hf20 : SFact.Holds W (Bracket.fact (0,8,7) true) := by
    apply Bracket.fact_intro (0,8,7) true
    exact p.entry_cap_outside (k := 0) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb21 := (Bracket.fact (0,8,7) true) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  exact ht21

def seeds : List Endpoint := [⟨459, false, (367197019989/1000000000000)⟩, ⟨389, false, (7366748469/11000000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (24015253219/55000000000)⟩, ⟨135, false, (412553/500000)⟩, ⟨349, false, (78937246101/100000000000)⟩, ⟨345, false, (227636094851/500000000000)⟩, ⟨289, false, (873249/1000000)⟩, ⟨128, false, (9129332585201/11000000000000)⟩, ⟨259, false, (139671/200000)⟩, ⟨125, false, (781532545507/1000000000000)⟩, ⟨249, false, (873249/1000000)⟩, ⟨124, false, (861566765497/1000000000000)⟩, ⟨245, false, (328983325929/500000000000)⟩, ⟨18, false, (366859/500000)⟩, ⟨58, false, (390288282333/500000000000)⟩, ⟨15, false, (151348781027/250000000000)⟩, ⟨49, false, (6377696699/7812500000)⟩, ⟨14, false, (366859/500000)⟩, ⟨45, false, (2558492253/3906250000)⟩, ⟨38, false, (2990626471309/5500000000000)⟩, ⟨13, false, (151348781027/250000000000)⟩, ⟨35, false, (412553/500000)⟩, ⟨34, false, (374817083537/500000000000)⟩, ⟨28, false, (5326035051149/11000000000000)⟩, ⟨27, false, (234651711633/500000000000)⟩, ⟨12, false, (182634516547/500000000000)⟩, ⟨25, false, (626640125521/1000000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (592415186669/2200000000000)⟩, ⟨156, true, (186550575237/1000000000000)⟩, ⟨489, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (155339775757/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (279/1000)⟩, ⟨135, true, (541610239047/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (67179100833/125000000000)⟩, ⟨345, true, (87447/500000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨128, true, (347/500)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨89, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨58, true, (2040306551037/5500000000000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (5855982397/15625000000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hbox : BoundsRppmpmppp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,5,9) true (367197019989/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppp.Stage1.terminalBox 4 5 9 true
              [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), (1,[]), (1,[3, 12])] ((367197019989/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (7366748469/11000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppp.Stage1.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((7366748469/11000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,8) false (24015253219/55000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppp.Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((24015253219/55000000000))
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
    cap_seed hs (3,4,9) true (78937246101/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppp.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((78937246101/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (227636094851/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppp.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((227636094851/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (873249/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppp.Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((873249/1000000))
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
    cap_seed hs (2,5,9) true (139671/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppp.Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((139671/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (781532545507/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppp.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((781532545507/1000000000000))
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
    cap_seed hs (0,1,8) false (366859/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppp.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((366859/500000))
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
    cap_seed hs (0,4,9) true (6377696699/7812500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppp.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((6377696699/7812500000))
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
    cap_seed hs (0,2,1) true (182634516547/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppp.Stage1.terminalBox 0 2 1 true
              [(1,[1, 5]), (-1,[0, 1])] ((182634516547/500000000000))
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
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (592415186669/2200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppp.Stage1.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-592415186669/2200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (5,1,6) true (186550575237/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppp.Stage1.terminalBox 5 1 6 false
              [(1,[4, 7]), (1,[5, 6]), (-1,[4, 5]), (-1,[6])] ((-186550575237/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (2040306551037/5500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmppp.Stage1.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-2040306551037/5500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (-1,[36, 58]), (1,[38, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [[(-1,[245, 269]), (1,[246, 259]), (-1,[249, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,5,6,8,9⟩
def clause : Clause := [[(-1,[256, 289]), (-1,[258, 269]), (1,[259, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,2,3,8,9⟩
def clause : Clause := [[(-1,[234, 489]), (1,[248, 349]), (-1,[249, 348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,2,5,8,9⟩
def clause : Clause := [[(1,[245, 489]), (-1,[248, 459]), (-1,[249, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,2,4,7,8⟩
def clause : Clause := [[(-1,[124, 178]), (-1,[127, 148]), (1,[128, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨1,2,5,8,9⟩
def clause : Clause := [[(1,[125, 189]), (-1,[128, 159]), (-1,[129, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨6,0,3,1,8⟩
def clause : Clause := [[(-1,[36, 168]), (1,[16, 368]), (-1,[68, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨7,0,2,4,1⟩
def clause : Clause := [[(-1,[27, 147]), (-1,[47, 127]), (1,[17, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨8,2,3,4,1⟩
def clause : Clause := [[(-1,[238, 148]), (1,[248, 138]), (-1,[128, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 4 2 3 5 7
def clause : Clause := [[(-1,[235, 47]), (-1,[357, 24]), (-1,[257, 34]), (1,[237, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 0 4 2 1 7 8
def clause : Clause := [[(-1,[127, 48]), (-1,[178, 24]), (1,[278, 14]), (-1,[128, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 0 4 3 5 6 7
def clause : Clause := [[(-1,[356, 47]), (-1,[567, 34]), (1,[367, 45]), (-1,[357, 46])]]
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
def rel : Relation := Relation.six 0 8 2 5 1 6
def clause : Clause := [[(-1,[125, 68]), (1,[156, 28]), (-1,[126, 58]), (-1,[256, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 0 8 2 5 6 9
def clause : Clause := [[(-1,[256, 89]), (1,[569, 28]), (-1,[269, 58]), (-1,[259, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 0 8 2 1 6 7
def clause : Clause := [[(-1,[126, 78]), (1,[167, 28]), (-1,[267, 18]), (-1,[127, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 0 8 2 6 7 9
def clause : Clause := [[(-1,[267, 89]), (1,[679, 28]), (-1,[279, 68]), (-1,[269, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 2 5 0 3 6 8
def clause : Clause := [[(-1,[36, 258]), (1,[368, 25]), (-1,[68, 235]), (-1,[38, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 2 6 0 1 7 8
def clause : Clause := [[(1,[17, 268]), (-1,[178, 26]), (-1,[78, 126]), (-1,[18, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 2 8 3 1 7 9
def clause : Clause := [[(1,[137, 289]), (-1,[179, 238]), (-1,[379, 128]), (-1,[139, 278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 2 9 4 1 7 8
def clause : Clause := [[(1,[147, 289]), (-1,[178, 249]), (-1,[478, 129]), (-1,[148, 279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 3 8 0 4 1 7
def clause : Clause := [[(1,[14, 378]), (-1,[147, 38]), (-1,[17, 348]), (-1,[47, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 1 8 0 2 4 7
def clause : Clause := [[(-1,[24, 178]), (1,[247, 18]), (-1,[47, 128]), (-1,[27, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 1 8 0 2 5 7
def clause : Clause := [[(-1,[25, 178]), (-1,[257, 18]), (1,[57, 128]), (-1,[27, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 1 8 0 3 4 7
def clause : Clause := [[(-1,[34, 178]), (1,[347, 18]), (-1,[47, 138]), (-1,[37, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 1 8 2 4 5 7
def clause : Clause := [[(-1,[245, 178]), (1,[457, 128]), (-1,[257, 148]), (-1,[247, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 1 8 2 4 7 9
def clause : Clause := [[(-1,[247, 189]), (1,[479, 128]), (-1,[279, 148]), (-1,[249, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 6 7 2 4 1 8
def clause : Clause := [[(1,[124, 678]), (-1,[148, 267]), (-1,[128, 467]), (-1,[248, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 7 8 2 4 5 1
def clause : Clause := [[(-1,[245, 178]), (-1,[145, 278]), (-1,[125, 478]), (1,[124, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 7 8 2 4 1 9
def clause : Clause := [[(1,[124, 789]), (-1,[149, 278]), (-1,[129, 478]), (-1,[249, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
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
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (0,1,7,8)
def clause : Clause := [[(-1,[17]), (-1,[78]), (1,[18]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [[(-1,[257]), (-1,[278]), (1,[258]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (1,[279]), (-1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(1,[356]), (-1,[367]), (-1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (3,1,7,8)
def clause : Clause := [[(-1,[137]), (-1,[378]), (1,[138]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (1,6,7,8)
def clause : Clause := [[(-1,[167]), (-1,[178]), (1,[168]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (6,7,8,9)
def clause : Clause := [[(-1,[678]), (1,[689]), (-1,[679]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.supportPent (0,7,4,8,2) false
def clause : Clause := [(rel.index facts true).getD []]
end C63

namespace C64
def rel : Relation := Relation.supportPent (2,0,1,9,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C64

namespace C65
def rel : Relation := Relation.supportPent (3,8,4,7,0) true
def clause : Clause := [(rel.index facts true).getD []]
end C65

namespace C66
def rel : Relation := Relation.supportPent (3,7,9,1,0) true
def clause : Clause := [(rel.index facts true).getD []]
end C66

namespace C67
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C67

namespace C68
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C68

namespace C69
def terms : SignedPoly := [((-10137/20000),[]), (1,[(1,2,4)]), (1,[(2,6,7)]), (1,[(4,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C69

namespace C70
def terms : SignedPoly := [((-10137/20000),[]), (1,[(9,2,4)]), (1,[(2,6,7)]), (1,[(4,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C70

namespace C71
def terms : SignedPoly := [((-10137/20000),[]), (1,[(1,2,8)]), (1,[(2,6,7)]), (1,[(8,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C71

namespace C72
def terms : SignedPoly := [((-10137/20000),[]), (1,[(9,2,8)]), (1,[(2,6,7)]), (1,[(8,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C72

namespace C73
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [[(1,[25]), (-1,[26]), (-1,[256]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.fan (0,1,8) 7
def clause : Clause := [[(1,[18]), (-1,[17]), (-1,[178]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.fan (2,1,8) 7
def clause : Clause := [[(1,[128]), (-1,[127]), (-1,[178]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [[(1,[456]), (-1,[457]), (-1,[567]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨0,3,1,6,8⟩
def clause : Clause := [[(-1,[13, 68]), (-1,[36, 18]), (1,[38, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨2,4,1,6,7⟩
def clause : Clause := [[(-1,[124, 267]), (1,[246, 127]), (-1,[247, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨2,4,1,6,9⟩
def clause : Clause := [[(-1,[124, 269]), (-1,[246, 129]), (1,[249, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨2,1,6,7,8⟩
def clause : Clause := [[(-1,[126, 278]), (1,[127, 268]), (-1,[128, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨2,1,6,8,9⟩
def clause : Clause := [[(1,[126, 289]), (-1,[128, 269]), (-1,[129, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [[(-1,[34, 458]), (-1,[45, 348]), (1,[48, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨1,0,2,8,9⟩
def clause : Clause := [[(-1,[12, 189]), (1,[18, 129]), (-1,[19, 128])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨8,0,2,1,9⟩
def clause : Clause := [[(-1,[28, 189]), (-1,[18, 289]), (1,[89, 128])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨8,2,3,4,9⟩
def clause : Clause := [[(-1,[238, 489]), (1,[248, 389]), (-1,[289, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.six 0 8 2 3 6 7
def clause : Clause := [[(-1,[236, 78]), (1,[367, 28]), (-1,[267, 38]), (-1,[237, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.six 2 7 0 3 6 8
def clause : Clause := [[(-1,[36, 278]), (1,[368, 27]), (-1,[68, 237]), (-1,[38, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.six 4 7 0 3 5 8
def clause : Clause := [[(-1,[35, 478]), (-1,[358, 47]), (1,[58, 347]), (-1,[38, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.six 1 8 0 2 7 9
def clause : Clause := [[(-1,[27, 189]), (-1,[279, 18]), (1,[79, 128]), (-1,[29, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.six 1 8 2 4 6 7
def clause : Clause := [[(-1,[246, 178]), (-1,[467, 128]), (-1,[267, 148]), (1,[247, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.affine (3,7,8,9)
def clause : Clause := [[(-1,[378]), (1,[389]), (-1,[379]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.fan (0,8,9) 7
def clause : Clause := [[(1,[89]), (-1,[78]), (-1,[789]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.fan (2,5,8) 7
def clause : Clause := [[(1,[258]), (-1,[257]), (-1,[578]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.fan (3,1,8) 7
def clause : Clause := [[(1,[138]), (-1,[137]), (-1,[178]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.plucker ⟨6,2,4,1,7⟩
def clause : Clause := [[(1,[246, 167]), (-1,[126, 467]), (-1,[267, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.plucker ⟨7,2,4,1,8⟩
def clause : Clause := [[(-1,[247, 178]), (-1,[127, 478]), (1,[278, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.plucker ⟨8,2,3,4,5⟩
def clause : Clause := [[(-1,[238, 458]), (1,[248, 358]), (-1,[258, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.plucker ⟨8,3,4,5,1⟩
def clause : Clause := [[(-1,[348, 158]), (1,[358, 148]), (-1,[138, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.six 2 9 0 4 7 8
def clause : Clause := [[(-1,[47, 289]), (-1,[478, 29]), (1,[78, 249]), (-1,[48, 279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.affine (2,1,7,8)
def clause : Clause := [[(-1,[127]), (-1,[278]), (1,[128]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.affine (2,7,8,9)
def clause : Clause := [[(-1,[278]), (1,[289]), (-1,[279]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.supportPent (4,5,9,1,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C113

namespace C114
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.plucker ⟨6,2,4,1,9⟩
def clause : Clause := [[(-1,[246, 169]), (1,[126, 469]), (-1,[269, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.plucker ⟨6,2,4,7,9⟩
def clause : Clause := [[(1,[246, 679]), (-1,[267, 469]), (-1,[269, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.plucker ⟨7,0,2,4,8⟩
def clause : Clause := [[(-1,[27, 478]), (-1,[47, 278]), (1,[78, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.plucker ⟨7,2,4,1,6⟩
def clause : Clause := [[(1,[247, 167]), (-1,[127, 467]), (-1,[267, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,7,4,8,2) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,0,1,9,7) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,8,4,7,0) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,7,9,1,0) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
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
    signed_clause hs C70.terms (by
      have hS := p.triangle_spread (i := 6) (j := 1) (k := 4) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 9) (b := 2) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 2) (c := 4) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 2)|+|sarea (W 6) (W 7) (W 4)| ≤ sarea (W 9) (W 2) (W 4) at hS
      have hb : sarea (W 6) (W 7) (W 2) < 0 := Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C70.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 2) (W 6) (W 7),sarea_cycle (W 4) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C71.terms (by
      have hS := p.triangle_spread (i := 7) (j := 1) (k := 3) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 1) (b := 2) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 2) (c := 8) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 2)|+|sarea (W 6) (W 7) (W 8)| ≤ sarea (W 1) (W 2) (W 8) at hS
      have hb : sarea (W 6) (W 7) (W 2) < 0 := Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C71.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 2) (W 6) (W 7),sarea_cycle (W 8) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C72.terms (by
      have hS := p.triangle_spread (i := 6) (j := 1) (k := 3) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 9) (b := 2) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 2) (c := 8) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 2)|+|sarea (W 6) (W 7) (W 8)| ≤ sarea (W 9) (W 2) (W 8) at hS
      have hb : sarea (W 6) (W 7) (W 2) < 0 := Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C72.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 2) (W 6) (W 7),sarea_cycle (W 8) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel false (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel false (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,5,9,1,6) true (by decide +kernel) (by decide +kernel),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel false (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel true (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel true (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel true (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [24, 84, 70], ⟨268, false, (149093/500000)⟩⟩, ⟨.polynomial 1, [21, 80, 71], ⟨368, false, (357751/1000000)⟩⟩, ⟨.polynomial 2, [15, 62, 43], ⟨247, false, (471967/1000000)⟩⟩, ⟨.polynomial 3, [64, 61, 37], ⟨125, true, (7451/20000)⟩⟩, ⟨.polynomial 4, [85, 74, 83, 78, 24], ⟨56, true, (36429/200000)⟩⟩, ⟨.polynomial 5, [69, 59, 67, 66, 14], ⟨246, true, (64787/500000)⟩⟩, ⟨.polynomial 6, [67, 58, 65, 60, 5], ⟨259, true, (37933/125000)⟩⟩, ⟨.polynomial 6, [68, 59, 66, 61, 16], ⟨268, true, (64787/500000)⟩⟩]
def state0 : List Endpoint := [⟨268, true, (64787/500000)⟩, ⟨259, true, (37933/125000)⟩, ⟨246, true, (64787/500000)⟩, ⟨56, true, (36429/200000)⟩, ⟨125, true, (7451/20000)⟩, ⟨247, false, (471967/1000000)⟩, ⟨368, false, (357751/1000000)⟩, ⟨268, false, (149093/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [89, 57, 85, 59, 31], ⟨358, true, (15119/100000)⟩⟩, ⟨.polynomial 8, [76, 58, 74, 59, 11], ⟨234, true, (2751/25000)⟩⟩, ⟨.polynomial 9, [0, 45, 72, 59, 15], ⟨248, true, (11841/125000)⟩⟩, ⟨.polynomial 10, [0, 50, 73, 51, 24], ⟨489, true, (55741/500000)⟩⟩, ⟨.polynomial 11, [62, 52, 61, 54, 18], ⟨148, true, (28303/200000)⟩⟩, ⟨.polynomial 12, [98, 51, 85, 76, 31], ⟨129, true, (99753/1000000)⟩⟩, ⟨.polynomial 13, [94, 46, 86, 62, 30], ⟨139, true, (126061/1000000)⟩⟩, ⟨.polynomial 14, [78, 44, 72, 2, 23], ⟨147, true, (6267/50000)⟩⟩]
def state1 : List Endpoint := [⟨147, true, (6267/50000)⟩, ⟨139, true, (126061/1000000)⟩, ⟨129, true, (99753/1000000)⟩, ⟨148, true, (28303/200000)⟩, ⟨489, true, (55741/500000)⟩, ⟨248, true, (11841/125000)⟩, ⟨234, true, (2751/25000)⟩, ⟨358, true, (15119/100000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [72, 48, 2, 49, 26], ⟨189, true, (58477/500000)⟩⟩, ⟨.polynomial 16, [96, 47, 87, 62, 15], ⟨16, true, (1511/15625)⟩⟩, ⟨.polynomial 17, [101, 2, 93, 75, 15], ⟨17, true, (12907/100000)⟩⟩, ⟨.polynomial 18, [96, 59, 93, 68, 22], ⟨48, true, (27687/200000)⟩⟩, ⟨.polynomial 19, [85, 7, 76, 69, 22], ⟨248, true, (28153/250000)⟩⟩, ⟨.polynomial 20, [83, 53, 7, 60, 30], ⟨149, true, (13213/125000)⟩⟩, ⟨.polynomial 21, [90, 97, 68, 109, 82, 104, 41], ⟨237, true, (66223/500000)⟩⟩, ⟨.polynomial 22, [80, 3, 52, 110, 79, 98, 41], ⟨278, true, (17597/100000)⟩⟩]
def state2 : List Endpoint := [⟨278, true, (17597/100000)⟩, ⟨237, true, (66223/500000)⟩, ⟨149, true, (13213/125000)⟩, ⟨248, true, (28153/250000)⟩, ⟨48, true, (27687/200000)⟩, ⟨17, true, (12907/100000)⟩, ⟨16, true, (1511/15625)⟩, ⟨189, true, (58477/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [71, 99, 55, 106, 70, 100, 43], ⟨367, true, (21207/200000)⟩⟩, ⟨.polynomial 24, [88, 95, 12, 109, 4, 7, 33], ⟨46, true, (53373/500000)⟩⟩, ⟨.polynomial 25, [13, 109, 82, 101, 5, 7, 38], ⟨78, true, (137609/1000000)⟩⟩, ⟨.polynomial 26, [23, 97, 85, 101, 88, 100, 51], ⟨156, true, (196399/1000000)⟩⟩, ⟨.polynomial 27, [89, 97, 82, 102, 21, 98, 52], ⟨569, true, (18313/100000)⟩⟩, ⟨.polynomial 28, [87, 2, 84, 102, 86, 99, 53], ⟨167, true, (133609/1000000)⟩⟩, ⟨.polynomial 29, [85, 99, 83, 100, 84, 3, 54], ⟨679, true, (133609/1000000)⟩⟩, ⟨.polynomial 30, [110, 90, 101, 99, 108, 92, 58], ⟨368, true, (124219/1000000)⟩⟩]
def state3 : List Endpoint := [⟨368, true, (124219/1000000)⟩, ⟨679, true, (133609/1000000)⟩, ⟨167, true, (133609/1000000)⟩, ⟨569, true, (18313/100000)⟩, ⟨156, true, (196399/1000000)⟩, ⟨78, true, (137609/1000000)⟩, ⟨46, true, (53373/500000)⟩, ⟨367, true, (21207/200000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [61, 116, 5, 90, 105, 87, 31], ⟨17, true, (158939/1000000)⟩⟩, ⟨.polynomial 32, [61, 98, 76, 89, 18, 9, 40], ⟨137, true, (109217/1000000)⟩⟩, ⟨.polynomial 33, [63, 96, 70, 20, 21, 87, 41], ⟨147, true, (129747/1000000)⟩⟩, ⟨.polynomial 34, [0, 112, 2, 84, 110, 79, 53], ⟨378, true, (52423/500000)⟩⟩, ⟨.polynomial 35, [123, 65, 111, 92, 119, 23, 50], ⟨247, true, (177141/1000000)⟩⟩, ⟨.polynomial 36, [123, 66, 97, 110, 120, 70, 45], ⟨57, true, (3061/20000)⟩⟩, ⟨.polynomial 37, [120, 67, 113, 82, 116, 25, 52], ⟨347, true, (136679/1000000)⟩⟩, ⟨.polynomial 38, [103, 68, 99, 26, 2, 72, 47], ⟨457, true, (26149/250000)⟩⟩]
def state4 : List Endpoint := [⟨457, true, (26149/250000)⟩, ⟨347, true, (136679/1000000)⟩, ⟨57, true, (3061/20000)⟩, ⟨247, true, (177141/1000000)⟩, ⟨378, true, (52423/500000)⟩, ⟨147, true, (129747/1000000)⟩, ⟨137, true, (109217/1000000)⟩, ⟨17, true, (158939/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨457, true, (26149/250000)⟩, ⟨347, true, (136679/1000000)⟩, ⟨57, true, (3061/20000)⟩, ⟨247, true, (177141/1000000)⟩, ⟨378, true, (52423/500000)⟩, ⟨147, true, (129747/1000000)⟩, ⟨137, true, (109217/1000000)⟩, ⟨17, true, (158939/1000000)⟩, ⟨368, true, (124219/1000000)⟩, ⟨679, true, (133609/1000000)⟩, ⟨167, true, (133609/1000000)⟩, ⟨569, true, (18313/100000)⟩, ⟨156, true, (196399/1000000)⟩, ⟨78, true, (137609/1000000)⟩, ⟨46, true, (53373/500000)⟩, ⟨367, true, (21207/200000)⟩, ⟨278, true, (17597/100000)⟩, ⟨237, true, (66223/500000)⟩, ⟨149, true, (13213/125000)⟩, ⟨248, true, (28153/250000)⟩, ⟨48, true, (27687/200000)⟩, ⟨189, true, (58477/500000)⟩, ⟨129, true, (99753/1000000)⟩, ⟨148, true, (28303/200000)⟩, ⟨489, true, (55741/500000)⟩, ⟨358, true, (15119/100000)⟩, ⟨268, true, (64787/500000)⟩, ⟨246, true, (64787/500000)⟩, ⟨56, true, (36429/200000)⟩, ⟨125, true, (7451/20000)⟩, ⟨268, false, (149093/500000)⟩, ⟨459, false, (367197019989/1000000000000)⟩, ⟨389, false, (7366748469/11000000000)⟩, ⟨358, false, (24015253219/55000000000)⟩, ⟨135, false, (412553/500000)⟩, ⟨345, false, (227636094851/500000000000)⟩, ⟨289, false, (873249/1000000)⟩, ⟨128, false, (9129332585201/11000000000000)⟩, ⟨259, false, (139671/200000)⟩, ⟨125, false, (781532545507/1000000000000)⟩, ⟨249, false, (873249/1000000)⟩, ⟨124, false, (861566765497/1000000000000)⟩, ⟨245, false, (328983325929/500000000000)⟩, ⟨18, false, (366859/500000)⟩, ⟨58, false, (390288282333/500000000000)⟩, ⟨15, false, (151348781027/250000000000)⟩, ⟨49, false, (6377696699/7812500000)⟩, ⟨14, false, (366859/500000)⟩, ⟨45, false, (2558492253/3906250000)⟩, ⟨38, false, (2990626471309/5500000000000)⟩, ⟨13, false, (151348781027/250000000000)⟩, ⟨35, false, (412553/500000)⟩, ⟨34, false, (374817083537/500000000000)⟩, ⟨28, false, (5326035051149/11000000000000)⟩, ⟨27, false, (234651711633/500000000000)⟩, ⟨12, false, (182634516547/500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (592415186669/2200000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (155339775757/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (541610239047/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (67179100833/125000000000)⟩, ⟨345, true, (87447/500000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨128, true, (347/500)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 26, 27, 28, 31, 32, 34, 35, 36, 39, 40, 41, 43, 44, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 69, 71, 72, 73, 76, 77, 79, 80, 82, 83, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 100, 101, 102, 103, 104, 105, 106, 110, 111, 112, 115, 119, 121, 123, 124, 125, 128] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [3, 21, 73, 23, 80, 56, 37], ⟨479, true, (75151/500000)⟩⟩, ⟨.polynomial 40, [24, 76, 77, 62, 20, 11, 42], ⟨678, true, (107651/1000000)⟩⟩, ⟨.polynomial 41, [84, 58, 66, 18, 31, 62, 43], ⟨578, true, (102057/1000000)⟩⟩, ⟨.polynomial 42, [21, 19, 25, 63, 83, 59, 44], ⟨789, true, (107269/1000000)⟩⟩, ⟨.polynomial 43, [96, 89, 30], ⟨28, true, (157787/500000)⟩⟩, ⟨.polynomial 44, [56, 7, 72], ⟨37, false, (36191/62500)⟩⟩, ⟨.polynomial 45, [95, 92, 21], ⟨37, true, (58407/200000)⟩⟩, ⟨.polynomial 46, [96, 92, 15], ⟨38, true, (310219/1000000)⟩⟩]
def state5 : List Endpoint := [⟨38, true, (310219/1000000)⟩, ⟨37, true, (58407/200000)⟩, ⟨37, false, (36191/62500)⟩, ⟨28, true, (157787/500000)⟩, ⟨789, true, (107269/1000000)⟩, ⟨578, true, (102057/1000000)⟩, ⟨678, true, (107651/1000000)⟩, ⟨479, true, (75151/500000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 47, [96, 15, 13], ⟨14, true, (190843/500000)⟩⟩, ⟨.polynomial 48, [11, 22, 6], ⟨58, true, (98179/250000)⟩⟩, ⟨.polynomial 49, [17, 23, 66], ⟨18, true, (97387/250000)⟩⟩, ⟨.polynomial 50, [28, 89, 78], ⟨235, true, (159223/500000)⟩⟩, ⟨.polynomial 51, [15, 90, 12], ⟨245, true, (374737/1000000)⟩⟩, ⟨.polynomial 52, [16, 53, 12], ⟨279, false, (272903/500000)⟩⟩, ⟨.polynomial 53, [93, 91, 26], ⟨125, true, (382399/1000000)⟩⟩, ⟨.polynomial 54, [94, 89, 26], ⟨259, true, (36913/100000)⟩⟩]
def state6 : List Endpoint := [⟨259, true, (36913/100000)⟩, ⟨125, true, (382399/1000000)⟩, ⟨279, false, (272903/500000)⟩, ⟨245, true, (374737/1000000)⟩, ⟨235, true, (159223/500000)⟩, ⟨18, true, (97387/250000)⟩, ⟨58, true, (98179/250000)⟩, ⟨14, true, (190843/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 55, [94, 32, 13], ⟨258, true, (371027/1000000)⟩⟩, ⟨.polynomial 56, [94, 92, 27], ⟨127, true, (319609/1000000)⟩⟩, ⟨.polynomial 57, [93, 92, 27], ⟨279, true, (319609/1000000)⟩⟩, ⟨.polynomial 58, [86, 34, 76], ⟨356, true, (58407/200000)⟩⟩, ⟨.polynomial 59, [26, 24, 76], ⟨138, true, (307063/1000000)⟩⟩, ⟨.polynomial 60, [26, 82, 31], ⟨146, true, (89089/250000)⟩⟩, ⟨.polynomial 61, [32, 78, 20], ⟨168, true, (16713/50000)⟩⟩, ⟨.polynomial 62, [21, 32, 19], ⟨689, true, (348529/1000000)⟩⟩]
def state7 : List Endpoint := [⟨689, true, (348529/1000000)⟩, ⟨168, true, (16713/50000)⟩, ⟨146, true, (89089/250000)⟩, ⟨138, true, (307063/1000000)⟩, ⟨356, true, (58407/200000)⟩, ⟨279, true, (319609/1000000)⟩, ⟨127, true, (319609/1000000)⟩, ⟨258, true, (371027/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 63, [115, 77], ⟨78, true, (146949/1000000)⟩⟩, ⟨.polynomial 64, [116, 11], ⟨29, true, (130143/1000000)⟩⟩, ⟨.polynomial 65, [18, 20], ⟨378, true, (134623/1000000)⟩⟩, ⟨.polynomial 66, [20, 77], ⟨137, true, (119213/1000000)⟩⟩, ⟨.polynomial 67, [19, 76], ⟨15, true, (4291/31250)⟩⟩, ⟨.polynomial 68, [17, 71], ⟨234, true, (113629/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [84, 105, 116, 122, 22, 113, 3], ⟨368, true, (144293/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [84, 57, 116, 123, 119, 34, 91], ⟨467, true, (109161/1000000)⟩⟩]
def state8 : List Endpoint := [⟨467, true, (109161/1000000)⟩, ⟨368, true, (144293/1000000)⟩, ⟨234, true, (113629/1000000)⟩, ⟨15, true, (4291/31250)⟩, ⟨137, true, (119213/1000000)⟩, ⟨378, true, (134623/1000000)⟩, ⟨29, true, (130143/1000000)⟩, ⟨78, true, (146949/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [83, 12, 60, 121, 52, 101, 95], ⟨468, true, (109081/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [82, 2, 118, 122, 123, 23], ⟨56, true, (37173/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [83, 3, 119, 123, 85, 59], ⟨356, false, (103401/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [84, 4, 120, 124, 6, 103, 94], ⟨156, true, (229031/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,8, false⟩, [83, 41, 43, 124, 31, 55, 112], ⟨278, true, (111097/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [84, 42, 44, 125, 29, 106, 16], ⟨378, true, (9909/62500)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 6,8, false⟩, [85, 43, 45, 126, 123, 5, 15], ⟨678, true, (127063/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 7, 2,1, false⟩, [82, 95, 14, 46, 132, 76], ⟨127, false, (34171/62500)⟩⟩]
def state9 : List Endpoint := [⟨127, false, (34171/62500)⟩, ⟨678, true, (127063/1000000)⟩, ⟨378, true, (9909/62500)⟩, ⟨278, true, (111097/500000)⟩, ⟨156, true, (229031/1000000)⟩, ⟨356, false, (103401/200000)⟩, ⟨56, true, (37173/200000)⟩, ⟨468, true, (109081/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨127, false, (34171/62500)⟩, ⟨678, true, (127063/1000000)⟩, ⟨378, true, (9909/62500)⟩, ⟨278, true, (111097/500000)⟩, ⟨156, true, (229031/1000000)⟩, ⟨356, false, (103401/200000)⟩, ⟨56, true, (37173/200000)⟩, ⟨467, true, (109161/1000000)⟩, ⟨368, true, (144293/1000000)⟩, ⟨234, true, (113629/1000000)⟩, ⟨137, true, (119213/1000000)⟩, ⟨29, true, (130143/1000000)⟩, ⟨78, true, (146949/1000000)⟩, ⟨689, true, (348529/1000000)⟩, ⟨146, true, (89089/250000)⟩, ⟨279, true, (319609/1000000)⟩, ⟨127, true, (319609/1000000)⟩, ⟨258, true, (371027/1000000)⟩, ⟨259, true, (36913/100000)⟩, ⟨125, true, (382399/1000000)⟩, ⟨245, true, (374737/1000000)⟩, ⟨235, true, (159223/500000)⟩, ⟨18, true, (97387/250000)⟩, ⟨479, true, (75151/500000)⟩, ⟨347, true, (136679/1000000)⟩, ⟨247, true, (177141/1000000)⟩, ⟨679, true, (133609/1000000)⟩, ⟨167, true, (133609/1000000)⟩, ⟨46, true, (53373/500000)⟩, ⟨367, true, (21207/200000)⟩, ⟨149, true, (13213/125000)⟩, ⟨248, true, (28153/250000)⟩, ⟨189, true, (58477/500000)⟩, ⟨129, true, (99753/1000000)⟩, ⟨148, true, (28303/200000)⟩, ⟨489, true, (55741/500000)⟩, ⟨246, true, (64787/500000)⟩, ⟨268, false, (149093/500000)⟩, ⟨459, false, (367197019989/1000000000000)⟩, ⟨389, false, (7366748469/11000000000)⟩, ⟨358, false, (24015253219/55000000000)⟩, ⟨135, false, (412553/500000)⟩, ⟨345, false, (227636094851/500000000000)⟩, ⟨289, false, (873249/1000000)⟩, ⟨128, false, (9129332585201/11000000000000)⟩, ⟨259, false, (139671/200000)⟩, ⟨125, false, (781532545507/1000000000000)⟩, ⟨249, false, (873249/1000000)⟩, ⟨124, false, (861566765497/1000000000000)⟩, ⟨245, false, (328983325929/500000000000)⟩, ⟨18, false, (366859/500000)⟩, ⟨58, false, (390288282333/500000000000)⟩, ⟨15, false, (151348781027/250000000000)⟩, ⟨49, false, (6377696699/7812500000)⟩, ⟨14, false, (366859/500000)⟩, ⟨45, false, (2558492253/3906250000)⟩, ⟨38, false, (2990626471309/5500000000000)⟩, ⟨13, false, (151348781027/250000000000)⟩, ⟨35, false, (412553/500000)⟩, ⟨34, false, (374817083537/500000000000)⟩, ⟨28, false, (5326035051149/11000000000000)⟩, ⟨12, false, (182634516547/500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (592415186669/2200000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (155339775757/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (541610239047/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (67179100833/125000000000)⟩, ⟨345, true, (87447/500000)⟩, ⟨289, true, (347/500)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨128, true, (347/500)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 14, 15, 16, 18, 21, 22, 23, 24, 25, 27, 28, 29, 39, 41, 43, 49, 50, 54, 55, 58, 59, 61, 62, 63, 64, 67, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 117, 118, 119, 120, 121, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [48, 14, 80, 36, 18, 66, 64], ⟨569, true, (207211/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,1, true⟩, [48, 24, 16, 26, 49, 31], ⟨147, false, (17501/50000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,5, true⟩, [47, 1, 79, 84, 51, 40], ⟨456, false, (66453/125000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 1,8, false⟩, [48, 2, 80, 85, 47, 68, 35], ⟨168, false, (557459/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [4, 31, 82, 84, 13, 78, 28], ⟨346, true, (189639/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 0,2, true⟩, [49, 67, 8, 21, 66, 65], ⟨27, false, (398093/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 0,3, true⟩, [50, 68, 9, 22, 102, 63, 62], ⟨37, false, (503397/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 2,9, false⟩, [51, 69, 10, 23, 40, 50], ⟨279, false, (514901/1000000)⟩⟩]
def state10 : List Endpoint := [⟨279, false, (514901/1000000)⟩, ⟨37, false, (503397/1000000)⟩, ⟨27, false, (398093/1000000)⟩, ⟨346, true, (189639/1000000)⟩, ⟨168, false, (557459/1000000)⟩, ⟨456, false, (66453/125000)⟩, ⟨147, false, (17501/50000)⟩, ⟨569, true, (207211/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(2,8,1), 7, 4,5, false⟩, [52, 70, 11, 24, 28, 76, 75], ⟨457, true, (7063/50000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 4,1, false⟩, [53, 71, 12, 25, 93, 43], ⟨147, true, (16533/125000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 4,9, false⟩, [54, 72, 13, 26, 93, 40, 45], ⟨479, true, (173851/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 5,1, false⟩, [55, 73, 14, 27, 30, 76], ⟨157, true, (146549/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 5,8, true⟩, [56, 74, 15, 28, 29, 77], ⟨578, true, (28417/250000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 8,9, false⟩, [57, 75, 16, 29, 89, 45], ⟨789, true, (54539/500000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,4, false⟩, [6, 40, 91, 92, 39, 97], ⟨246, true, (157343/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,8, false⟩, [7, 41, 92, 93, 18, 91], ⟨268, true, (4137/25000)⟩⟩]
def state11 : List Endpoint := [⟨268, true, (4137/25000)⟩, ⟨246, true, (157343/1000000)⟩, ⟨789, true, (54539/500000)⟩, ⟨578, true, (28417/250000)⟩, ⟨157, true, (146549/1000000)⟩, ⟨479, true, (173851/1000000)⟩, ⟨147, true, (16533/125000)⟩, ⟨457, true, (7063/50000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(2,7,9), 6, 4,1, true⟩, [8, 42, 93, 94, 64, 14, 46], ⟨146, false, (594467/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [60, 30, 94, 1, 112, 39, 106], ⟨16, true, (62291/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [61, 4, 33, 21, 113, 40, 107], ⟨17, true, (3149/15625)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [60, 7, 29, 90, 92, 86, 53], ⟨478, true, (24617/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [25, 83, 49, 91, 112, 26], ⟨57, true, (2473/15625)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 2,3, false⟩, [18, 84, 28, 12, 30, 42, 107], ⟨237, true, (1429/10000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,8, false⟩, [5, 49, 29, 12, 53, 101, 6], ⟨278, true, (115567/500000)⟩⟩, ⟨.polynomial 69, [101, 30], ⟨124, true, (709011/1000000)⟩⟩]
def state12 : List Endpoint := [⟨124, true, (709011/1000000)⟩, ⟨278, true, (115567/500000)⟩, ⟨237, true, (1429/10000)⟩, ⟨57, true, (2473/15625)⟩, ⟨478, true, (24617/250000)⟩, ⟨17, true, (3149/15625)⟩, ⟨16, true, (62291/500000)⟩, ⟨146, false, (594467/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨124, true, (709011/1000000)⟩, ⟨278, true, (115567/500000)⟩, ⟨237, true, (1429/10000)⟩, ⟨57, true, (2473/15625)⟩, ⟨478, true, (24617/250000)⟩, ⟨17, true, (3149/15625)⟩, ⟨16, true, (62291/500000)⟩, ⟨268, true, (4137/25000)⟩, ⟨246, true, (157343/1000000)⟩, ⟨578, true, (28417/250000)⟩, ⟨479, true, (173851/1000000)⟩, ⟨457, true, (7063/50000)⟩, ⟨37, false, (503397/1000000)⟩, ⟨27, false, (398093/1000000)⟩, ⟨346, true, (189639/1000000)⟩, ⟨168, false, (557459/1000000)⟩, ⟨678, true, (127063/1000000)⟩, ⟨378, true, (9909/62500)⟩, ⟨156, true, (229031/1000000)⟩, ⟨56, true, (37173/200000)⟩, ⟨467, true, (109161/1000000)⟩, ⟨368, true, (144293/1000000)⟩, ⟨29, true, (130143/1000000)⟩, ⟨78, true, (146949/1000000)⟩, ⟨279, true, (319609/1000000)⟩, ⟨127, true, (319609/1000000)⟩, ⟨247, true, (177141/1000000)⟩, ⟨46, true, (53373/500000)⟩, ⟨248, true, (28153/250000)⟩, ⟨189, true, (58477/500000)⟩, ⟨129, true, (99753/1000000)⟩, ⟨148, true, (28303/200000)⟩, ⟨268, false, (149093/500000)⟩, ⟨389, false, (7366748469/11000000000)⟩, ⟨358, false, (24015253219/55000000000)⟩, ⟨345, false, (227636094851/500000000000)⟩, ⟨289, false, (873249/1000000)⟩, ⟨128, false, (9129332585201/11000000000000)⟩, ⟨259, false, (139671/200000)⟩, ⟨125, false, (781532545507/1000000000000)⟩, ⟨249, false, (873249/1000000)⟩, ⟨124, false, (861566765497/1000000000000)⟩, ⟨245, false, (328983325929/500000000000)⟩, ⟨18, false, (366859/500000)⟩, ⟨58, false, (390288282333/500000000000)⟩, ⟨15, false, (151348781027/250000000000)⟩, ⟨49, false, (6377696699/7812500000)⟩, ⟨14, false, (366859/500000)⟩, ⟨45, false, (2558492253/3906250000)⟩, ⟨38, false, (2990626471309/5500000000000)⟩, ⟨13, false, (151348781027/250000000000)⟩, ⟨35, false, (412553/500000)⟩, ⟨34, false, (374817083537/500000000000)⟩, ⟨28, false, (5326035051149/11000000000000)⟩, ⟨12, false, (182634516547/500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (592415186669/2200000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (155339775757/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (541610239047/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (67179100833/125000000000)⟩, ⟨345, true, (87447/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 13, 15, 17, 18, 19, 20, 25, 26, 28, 30, 31, 32, 35, 36, 39, 40, 49, 52, 55, 56, 57, 58, 61, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 104, 105, 106, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 70, [70, 20], ⟨249, true, (709011/1000000)⟩⟩, ⟨.polynomial 71, [71, 17], ⟨128, true, (726913/1000000)⟩⟩, ⟨.polynomial 72, [72, 18], ⟨289, true, (726913/1000000)⟩⟩, ⟨.polynomial 73, [86, 30, 11], ⟨24, true, (357089/1000000)⟩⟩, ⟨.polynomial 74, [87, 23, 77], ⟨25, true, (74373/200000)⟩⟩, ⟨.polynomial 0, [88, 81, 12], ⟨28, true, (8787/25000)⟩⟩, ⟨.polynomial 75, [86, 33, 20], ⟨34, true, (77877/200000)⟩⟩, ⟨.polynomial 76, [87, 13, 70], ⟨13, true, (155291/500000)⟩⟩]
def state13 : List Endpoint := [⟨13, true, (155291/500000)⟩, ⟨34, true, (77877/200000)⟩, ⟨28, true, (8787/25000)⟩, ⟨25, true, (74373/200000)⟩, ⟨24, true, (357089/1000000)⟩, ⟨289, true, (726913/1000000)⟩, ⟨128, true, (726913/1000000)⟩, ⟨249, true, (709011/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 1, [88, 84, 29], ⟨38, true, (330293/1000000)⟩⟩, ⟨.polynomial 77, [88, 12, 20], ⟨45, true, (98133/250000)⟩⟩, ⟨.polynomial 78, [13, 33, 19], ⟨58, true, (418889/1000000)⟩⟩, ⟨.polynomial 79, [16, 34, 66], ⟨18, true, (88297/200000)⟩⟩, ⟨.polynomial 80, [14, 84, 76], ⟨235, true, (3289/10000)⟩⟩, ⟨.polynomial 2, [39, 85, 24], ⟨245, true, (411401/1000000)⟩⟩, ⟨.polynomial 3, [87, 85, 32], ⟨125, true, (415031/1000000)⟩⟩, ⟨.polynomial 81, [52, 16, 70], ⟨127, false, (252903/500000)⟩⟩]
def state14 : List Endpoint := [⟨127, false, (252903/500000)⟩, ⟨125, true, (415031/1000000)⟩, ⟨245, true, (411401/1000000)⟩, ⟨235, true, (3289/10000)⟩, ⟨18, true, (88297/200000)⟩, ⟨58, true, (418889/1000000)⟩, ⟨45, true, (98133/250000)⟩, ⟨38, true, (330293/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 82, [27, 36, 72], ⟨456, true, (343421/1000000)⟩⟩, ⟨.polynomial 4, [98, 93, 97, 6, 66], ⟨56, true, (95171/500000)⟩⟩, ⟨.polynomial 83, [10, 94, 98, 6, 67], ⟨16, true, (128629/1000000)⟩⟩, ⟨.polynomial 84, [19, 89, 45, 90, 3], ⟨246, true, (40733/250000)⟩⟩, ⟨.polynomial 85, [20, 89, 0, 50, 60], ⟨126, true, (2353/25000)⟩⟩, ⟨.polynomial 86, [0, 22, 19, 91, 5], ⟨268, true, (176663/1000000)⟩⟩, ⟨.polynomial 87, [20, 91, 52, 0, 58], ⟨126, true, (19519/200000)⟩⟩, ⟨.polynomial 7, [104, 89, 14, 91, 75], ⟨358, true, (163157/1000000)⟩⟩]
def state15 : List Endpoint := [⟨358, true, (163157/1000000)⟩, ⟨126, true, (19519/200000)⟩, ⟨268, true, (176663/1000000)⟩, ⟨126, true, (2353/25000)⟩, ⟨246, true, (40733/250000)⟩, ⟨16, true, (128629/1000000)⟩, ⟨56, true, (95171/500000)⟩, ⟨456, true, (343421/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 88, [17, 84, 14, 90, 59], ⟨48, true, (39931/250000)⟩⟩, ⟨.polynomial 10, [53, 84, 24, 85, 67], ⟨489, true, (116131/1000000)⟩⟩, ⟨.polynomial 89, [110, 55, 104, 24, 69], ⟨129, true, (106961/1000000)⟩⟩, ⟨.polynomial 13, [19, 84, 105, 92, 72], ⟨139, true, (4091/31250)⟩⟩, ⟨.polynomial 15, [26, 85, 1, 86, 67], ⟨189, true, (61677/500000)⟩⟩, ⟨.polynomial 90, [23, 0, 17, 26, 66], ⟨89, true, (10973/25000)⟩⟩, ⟨.polynomial 91, [104, 4, 27, 96, 63], ⟨248, true, (117071/1000000)⟩⟩, ⟨.polynomial 20, [30, 88, 4, 90, 69], ⟨149, true, (108663/1000000)⟩⟩]
def state16 : List Endpoint := [⟨149, true, (108663/1000000)⟩, ⟨248, true, (117071/1000000)⟩, ⟨89, true, (10973/25000)⟩, ⟨189, true, (61677/500000)⟩, ⟨139, true, (4091/31250)⟩, ⟨129, true, (106961/1000000)⟩, ⟨489, true, (116131/1000000)⟩, ⟨48, true, (39931/250000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 21, [19, 111, 96, 28, 104, 25, 80], ⟨237, true, (38173/250000)⟩⟩, ⟨.polynomial 24, [33, 109, 64, 116, 2, 14, 70], ⟨46, true, (113451/1000000)⟩⟩, ⟨.polynomial 25, [65, 116, 32, 113, 3, 39, 75], ⟨78, true, (37919/250000)⟩⟩, ⟨.polynomial 92, [110, 0, 105, 26, 2, 111, 88], ⟨367, true, (60951/500000)⟩⟩, ⟨.polynomial 28, [13, 1, 106, 24, 61, 112, 89], ⟨167, true, (4419/25000)⟩⟩, ⟨.polynomial 29, [107, 7, 61, 113, 106, 2, 90], ⟨679, true, (174827/1000000)⟩⟩, ⟨.polynomial 31, [93, 121, 3, 15, 26, 108, 70], ⟨17, true, (216341/1000000)⟩⟩, ⟨.polynomial 93, [119, 40, 115, 6, 30, 109, 52], ⟨368, true, (41707/250000)⟩⟩]
def state17 : List Endpoint := [⟨368, true, (41707/250000)⟩, ⟨17, true, (216341/1000000)⟩, ⟨679, true, (174827/1000000)⟩, ⟨167, true, (4419/25000)⟩, ⟨367, true, (60951/500000)⟩, ⟨78, true, (37919/250000)⟩, ⟨46, true, (113451/1000000)⟩, ⟨237, true, (38173/250000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨368, true, (41707/250000)⟩, ⟨17, true, (216341/1000000)⟩, ⟨679, true, (174827/1000000)⟩, ⟨167, true, (4419/25000)⟩, ⟨367, true, (60951/500000)⟩, ⟨78, true, (37919/250000)⟩, ⟨46, true, (113451/1000000)⟩, ⟨237, true, (38173/250000)⟩, ⟨149, true, (108663/1000000)⟩, ⟨248, true, (117071/1000000)⟩, ⟨189, true, (61677/500000)⟩, ⟨139, true, (4091/31250)⟩, ⟨129, true, (106961/1000000)⟩, ⟨489, true, (116131/1000000)⟩, ⟨48, true, (39931/250000)⟩, ⟨358, true, (163157/1000000)⟩, ⟨126, true, (19519/200000)⟩, ⟨268, true, (176663/1000000)⟩, ⟨246, true, (40733/250000)⟩, ⟨16, true, (128629/1000000)⟩, ⟨56, true, (95171/500000)⟩, ⟨456, true, (343421/1000000)⟩, ⟨127, false, (252903/500000)⟩, ⟨125, true, (415031/1000000)⟩, ⟨245, true, (411401/1000000)⟩, ⟨18, true, (88297/200000)⟩, ⟨38, true, (330293/1000000)⟩, ⟨25, true, (74373/200000)⟩, ⟨289, true, (726913/1000000)⟩, ⟨128, true, (726913/1000000)⟩, ⟨249, true, (709011/1000000)⟩, ⟨124, true, (709011/1000000)⟩, ⟨278, true, (115567/500000)⟩, ⟨478, true, (24617/250000)⟩, ⟨479, true, (173851/1000000)⟩, ⟨457, true, (7063/50000)⟩, ⟨37, false, (503397/1000000)⟩, ⟨27, false, (398093/1000000)⟩, ⟨168, false, (557459/1000000)⟩, ⟨378, true, (9909/62500)⟩, ⟨467, true, (109161/1000000)⟩, ⟨29, true, (130143/1000000)⟩, ⟨279, true, (319609/1000000)⟩, ⟨148, true, (28303/200000)⟩, ⟨358, false, (24015253219/55000000000)⟩, ⟨345, false, (227636094851/500000000000)⟩, ⟨289, false, (873249/1000000)⟩, ⟨128, false, (9129332585201/11000000000000)⟩, ⟨259, false, (139671/200000)⟩, ⟨125, false, (781532545507/1000000000000)⟩, ⟨249, false, (873249/1000000)⟩, ⟨124, false, (861566765497/1000000000000)⟩, ⟨245, false, (328983325929/500000000000)⟩, ⟨18, false, (366859/500000)⟩, ⟨58, false, (390288282333/500000000000)⟩, ⟨15, false, (151348781027/250000000000)⟩, ⟨49, false, (6377696699/7812500000)⟩, ⟨14, false, (366859/500000)⟩, ⟨45, false, (2558492253/3906250000)⟩, ⟨38, false, (2990626471309/5500000000000)⟩, ⟨13, false, (151348781027/250000000000)⟩, ⟨35, false, (412553/500000)⟩, ⟨28, false, (5326035051149/11000000000000)⟩, ⟨12, false, (182634516547/500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (592415186669/2200000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (155339775757/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (541610239047/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (67179100833/125000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 28, 31, 35, 37, 38, 39, 40, 41, 44, 50, 51, 52, 53, 55, 57, 60, 62, 64, 71, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 33, [64, 30, 33, 12, 43, 42, 46], ⟨147, true, (34841/250000)⟩⟩, ⟨.polynomial 94, [89, 34, 16, 87, 27, 36, 55], ⟨347, true, (83379/500000)⟩⟩, ⟨.polynomial 36, [29, 66, 81, 27, 91, 69, 49], ⟨57, true, (5677/31250)⟩⟩, ⟨.polynomial 95, [92, 13, 45, 28, 44, 67, 50], ⟨79, true, (113033/500000)⟩⟩, ⟨.polynomial 96, [22, 68, 44, 33, 82, 47, 42], ⟨247, true, (193133/1000000)⟩⟩, ⟨.polynomial 40, [48, 83, 34, 45, 14, 8, 56], ⟨678, true, (65697/500000)⟩⟩, ⟨.polynomial 41, [30, 70, 76, 38, 29, 39, 57], ⟨578, true, (66757/500000)⟩⟩, ⟨.polynomial 42, [15, 39, 19, 40, 37, 71, 58], ⟨789, true, (29477/250000)⟩⟩]
def state18 : List Endpoint := [⟨789, true, (29477/250000)⟩, ⟨578, true, (66757/500000)⟩, ⟨678, true, (65697/500000)⟩, ⟨247, true, (193133/1000000)⟩, ⟨79, true, (113033/500000)⟩, ⟨57, true, (5677/31250)⟩, ⟨347, true, (83379/500000)⟩, ⟨147, true, (34841/250000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 43, [98, 91, 25], ⟨28, true, (362663/1000000)⟩⟩, ⟨.polynomial 97, [96, 28, 81], ⟨13, true, (314629/1000000)⟩⟩, ⟨.polynomial 45, [97, 94, 14], ⟨37, true, (153951/500000)⟩⟩, ⟨.polynomial 46, [98, 94, 11], ⟨38, true, (88207/250000)⟩⟩, ⟨.polynomial 98, [98, 8, 46], ⟨49, true, (492917/1000000)⟩⟩, ⟨.polynomial 48, [10, 18, 6], ⟨58, true, (233427/500000)⟩⟩, ⟨.polynomial 49, [15, 19, 78], ⟨18, true, (461017/1000000)⟩⟩, ⟨.polynomial 50, [22, 94, 88], ⟨235, true, (84673/250000)⟩⟩]
def state19 : List Endpoint := [⟨235, true, (84673/250000)⟩, ⟨18, true, (461017/1000000)⟩, ⟨58, true, (233427/500000)⟩, ⟨49, true, (492917/1000000)⟩, ⟨38, true, (88207/250000)⟩, ⟨37, true, (153951/500000)⟩, ⟨13, true, (314629/1000000)⟩, ⟨28, true, (362663/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 52, [11, 66, 50], ⟨279, false, (101253/200000)⟩⟩, ⟨.polynomial 56, [33, 95, 20], ⟨127, true, (73471/200000)⟩⟩, ⟨.polynomial 57, [96, 95, 20], ⟨279, true, (360827/1000000)⟩⟩, ⟨.polynomial 58, [92, 23, 84], ⟨356, true, (153951/500000)⟩⟩, ⟨.polynomial 99, [59, 91, 12], ⟨389, true, (92363/250000)⟩⟩, ⟨.polynomial 61, [24, 85, 15], ⟨168, true, (200577/500000)⟩⟩, ⟨.polynomial 62, [16, 24, 14], ⟨689, true, (424129/1000000)⟩⟩, ⟨.polynomial 64, [112, 6], ⟨29, true, (140927/1000000)⟩⟩]
def state20 : List Endpoint := [⟨29, true, (140927/1000000)⟩, ⟨689, true, (424129/1000000)⟩, ⟨168, true, (200577/500000)⟩, ⟨389, true, (92363/250000)⟩, ⟨356, true, (153951/500000)⟩, ⟨279, true, (360827/1000000)⟩, ⟨127, true, (73471/200000)⟩, ⟨279, false, (101253/200000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 65, [12, 60], ⟨378, true, (22401/125000)⟩⟩, ⟨.polynomial 66, [14, 85], ⟨137, true, (12569/100000)⟩⟩, ⟨.polynomial 68, [10, 78], ⟨234, true, (60427/500000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [64, 105, 111, 117, 15, 108, 2], ⟨368, true, (86919/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [90, 45, 111, 118, 114, 23, 61], ⟨467, true, (113283/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [90, 9, 49, 116, 43, 104, 98], ⟨468, true, (117899/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [91, 103, 27, 19, 44, 105, 99], ⟨478, true, (2513/25000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [92, 104, 28, 20, 116, 42, 97], ⟨179, true, (101347/1000000)⟩⟩]
def state21 : List Endpoint := [⟨179, true, (101347/1000000)⟩, ⟨478, true, (2513/25000)⟩, ⟨468, true, (117899/1000000)⟩, ⟨467, true, (113283/1000000)⟩, ⟨368, true, (86919/500000)⟩, ⟨234, true, (60427/500000)⟩, ⟨137, true, (12569/100000)⟩, ⟨378, true, (22401/125000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [91, 4, 115, 119, 120, 18], ⟨56, true, (39709/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,1, true⟩, [92, 5, 116, 120, 23, 18], ⟨16, true, (66331/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [93, 6, 117, 121, 95, 49], ⟨356, false, (257479/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [94, 7, 118, 122, 120, 46, 45], ⟨169, true, (4187/40000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,8, false⟩, [93, 35, 37, 122, 27, 45, 65], ⟨278, true, (241017/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 6,8, false⟩, [94, 36, 38, 123, 120, 7, 15], ⟨678, true, (697/5000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 3,8, false⟩, [94, 72, 34, 124, 26, 113, 17], ⟨378, true, (179827/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,9, true⟩, [89, 73, 20, 34, 15, 26], ⟨79, true, (23173/100000)⟩⟩]
def state22 : List Endpoint := [⟨79, true, (23173/100000)⟩, ⟨378, true, (179827/1000000)⟩, ⟨678, true, (697/5000)⟩, ⟨278, true, (241017/1000000)⟩, ⟨169, true, (4187/40000)⟩, ⟨356, false, (257479/500000)⟩, ⟨16, true, (66331/500000)⟩, ⟨56, true, (39709/200000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨79, true, (23173/100000)⟩, ⟨378, true, (179827/1000000)⟩, ⟨678, true, (697/5000)⟩, ⟨278, true, (241017/1000000)⟩, ⟨169, true, (4187/40000)⟩, ⟨356, false, (257479/500000)⟩, ⟨16, true, (66331/500000)⟩, ⟨56, true, (39709/200000)⟩, ⟨179, true, (101347/1000000)⟩, ⟨478, true, (2513/25000)⟩, ⟨467, true, (113283/1000000)⟩, ⟨368, true, (86919/500000)⟩, ⟨234, true, (60427/500000)⟩, ⟨137, true, (12569/100000)⟩, ⟨29, true, (140927/1000000)⟩, ⟨689, true, (424129/1000000)⟩, ⟨279, true, (360827/1000000)⟩, ⟨127, true, (73471/200000)⟩, ⟨235, true, (84673/250000)⟩, ⟨18, true, (461017/1000000)⟩, ⟨58, true, (233427/500000)⟩, ⟨789, true, (29477/250000)⟩, ⟨578, true, (66757/500000)⟩, ⟨247, true, (193133/1000000)⟩, ⟨347, true, (83379/500000)⟩, ⟨679, true, (174827/1000000)⟩, ⟨167, true, (4419/25000)⟩, ⟨367, true, (60951/500000)⟩, ⟨78, true, (37919/250000)⟩, ⟨46, true, (113451/1000000)⟩, ⟨149, true, (108663/1000000)⟩, ⟨248, true, (117071/1000000)⟩, ⟨189, true, (61677/500000)⟩, ⟨139, true, (4091/31250)⟩, ⟨129, true, (106961/1000000)⟩, ⟨489, true, (116131/1000000)⟩, ⟨126, true, (19519/200000)⟩, ⟨456, true, (343421/1000000)⟩, ⟨127, false, (252903/500000)⟩, ⟨289, true, (726913/1000000)⟩, ⟨128, true, (726913/1000000)⟩, ⟨249, true, (709011/1000000)⟩, ⟨124, true, (709011/1000000)⟩, ⟨479, true, (173851/1000000)⟩, ⟨148, true, (28303/200000)⟩, ⟨358, false, (24015253219/55000000000)⟩, ⟨345, false, (227636094851/500000000000)⟩, ⟨289, false, (873249/1000000)⟩, ⟨128, false, (9129332585201/11000000000000)⟩, ⟨259, false, (139671/200000)⟩, ⟨125, false, (781532545507/1000000000000)⟩, ⟨249, false, (873249/1000000)⟩, ⟨124, false, (861566765497/1000000000000)⟩, ⟨245, false, (328983325929/500000000000)⟩, ⟨18, false, (366859/500000)⟩, ⟨15, false, (151348781027/250000000000)⟩, ⟨14, false, (366859/500000)⟩, ⟨45, false, (2558492253/3906250000)⟩, ⟨38, false, (2990626471309/5500000000000)⟩, ⟨13, false, (151348781027/250000000000)⟩, ⟨35, false, (412553/500000)⟩, ⟨28, false, (5326035051149/11000000000000)⟩, ⟨12, false, (182634516547/500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (592415186669/2200000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (155339775757/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (541610239047/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (67179100833/125000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 21, 22, 24, 25, 26, 32, 33, 35, 38, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 53, 56, 61, 62, 68, 69, 70, 71, 74, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 129, 130, 131] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 4,1, true⟩, [51, 43, 16, 23, 52, 30], ⟨147, false, (145493/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 1,8, false⟩, [52, 44, 17, 24, 49, 45, 33], ⟨178, false, (108849/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [40, 28, 79, 38, 14, 77, 26], ⟨346, true, (41261/200000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 0,2, true⟩, [51, 66, 6, 20, 65, 64], ⟨27, false, (98849/250000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 2,1, false⟩, [52, 67, 7, 21, 52], ⟨127, false, (495923/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 2,9, false⟩, [53, 68, 8, 22, 39, 52], ⟨279, false, (24537/50000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 4,1, false⟩, [54, 69, 9, 23, 48, 50], ⟨147, true, (142087/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 4,9, false⟩, [55, 70, 10, 24, 48, 37, 42], ⟨479, true, (179241/1000000)⟩⟩]
def state23 : List Endpoint := [⟨479, true, (179241/1000000)⟩, ⟨147, true, (142087/1000000)⟩, ⟨279, false, (24537/50000)⟩, ⟨127, false, (495923/1000000)⟩, ⟨27, false, (98849/250000)⟩, ⟨346, true, (41261/200000)⟩, ⟨178, false, (108849/500000)⟩, ⟨147, false, (145493/500000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(2,7,9), 6, 2,4, false⟩, [2, 33, 84, 85, 31, 49], ⟨246, true, (34193/200000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,8, false⟩, [3, 34, 85, 86, 12, 48], ⟨268, true, (22929/125000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 4,1, true⟩, [4, 35, 86, 87, 62, 9, 40], ⟨146, false, (569569/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 1,7, false⟩, [5, 36, 87, 88, 6, 19], ⟨167, false, (288753/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 1,8, false⟩, [6, 37, 88, 89, 60, 10, 44], ⟨168, false, (66657/125000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 2,1, true⟩, [60, 28, 89, 3, 53, 47], ⟨126, true, (99883/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [61, 35, 30, 17, 103, 33, 98], ⟨17, true, (30633/125000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 1,9, true⟩, [20, 79, 42, 87, 48, 80, 19], ⟨179, true, (20391/200000)⟩⟩]
def state24 : List Endpoint := [⟨179, true, (20391/200000)⟩, ⟨17, true, (30633/125000)⟩, ⟨126, true, (99883/1000000)⟩, ⟨168, false, (66657/125000)⟩, ⟨167, false, (288753/1000000)⟩, ⟨146, false, (569569/1000000)⟩, ⟨268, true, (22929/125000)⟩, ⟨246, true, (34193/200000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 2,8, false⟩, [5, 42, 26, 9, 47, 56, 6], ⟨278, true, (127459/500000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 4,5, false⟩, [4, 19, 80, 43, 86, 54, 85], ⟨457, true, (152969/1000000)⟩⟩, ⟨.polynomial 71, [95, 20], ⟨128, true, (2957/4000)⟩⟩, ⟨.polynomial 72, [96, 21], ⟨289, true, (2957/4000)⟩⟩, ⟨.polynomial 73, [108, 49, 11], ⟨24, true, (47177/125000)⟩⟩, ⟨.polynomial 74, [109, 28, 100], ⟨25, true, (76909/200000)⟩⟩, ⟨.polynomial 75, [108, 51, 19], ⟨34, true, (103189/250000)⟩⟩, ⟨.polynomial 76, [109, 29, 94], ⟨13, true, (159331/500000)⟩⟩]
def state25 : List Endpoint := [⟨13, true, (159331/500000)⟩, ⟨34, true, (103189/250000)⟩, ⟨25, true, (76909/200000)⟩, ⟨24, true, (47177/125000)⟩, ⟨289, true, (2957/4000)⟩, ⟨128, true, (2957/4000)⟩, ⟨457, true, (152969/1000000)⟩, ⟨278, true, (127459/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨13, true, (159331/500000)⟩, ⟨34, true, (103189/250000)⟩, ⟨25, true, (76909/200000)⟩, ⟨24, true, (47177/125000)⟩, ⟨289, true, (2957/4000)⟩, ⟨128, true, (2957/4000)⟩, ⟨457, true, (152969/1000000)⟩, ⟨278, true, (127459/500000)⟩, ⟨179, true, (20391/200000)⟩, ⟨17, true, (30633/125000)⟩, ⟨126, true, (99883/1000000)⟩, ⟨168, false, (66657/125000)⟩, ⟨167, false, (288753/1000000)⟩, ⟨146, false, (569569/1000000)⟩, ⟨479, true, (179241/1000000)⟩, ⟨147, true, (142087/1000000)⟩, ⟨27, false, (98849/250000)⟩, ⟨79, true, (23173/100000)⟩, ⟨378, true, (179827/1000000)⟩, ⟨56, true, (39709/200000)⟩, ⟨478, true, (2513/25000)⟩, ⟨467, true, (113283/1000000)⟩, ⟨368, true, (86919/500000)⟩, ⟨137, true, (12569/100000)⟩, ⟨29, true, (140927/1000000)⟩, ⟨279, true, (360827/1000000)⟩, ⟨235, true, (84673/250000)⟩, ⟨58, true, (233427/500000)⟩, ⟨789, true, (29477/250000)⟩, ⟨578, true, (66757/500000)⟩, ⟨247, true, (193133/1000000)⟩, ⟨167, true, (4419/25000)⟩, ⟨78, true, (37919/250000)⟩, ⟨248, true, (117071/1000000)⟩, ⟨189, true, (61677/500000)⟩, ⟨129, true, (106961/1000000)⟩, ⟨358, false, (24015253219/55000000000)⟩, ⟨345, false, (227636094851/500000000000)⟩, ⟨289, false, (873249/1000000)⟩, ⟨128, false, (9129332585201/11000000000000)⟩, ⟨259, false, (139671/200000)⟩, ⟨125, false, (781532545507/1000000000000)⟩, ⟨249, false, (873249/1000000)⟩, ⟨124, false, (861566765497/1000000000000)⟩, ⟨245, false, (328983325929/500000000000)⟩, ⟨18, false, (366859/500000)⟩, ⟨15, false, (151348781027/250000000000)⟩, ⟨14, false, (366859/500000)⟩, ⟨45, false, (2558492253/3906250000)⟩, ⟨38, false, (2990626471309/5500000000000)⟩, ⟨13, false, (151348781027/250000000000)⟩, ⟨35, false, (412553/500000)⟩, ⟨28, false, (5326035051149/11000000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (592415186669/2200000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (541610239047/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (67179100833/125000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 20, 24, 25, 31, 33, 34, 35, 37, 38, 40, 42, 44, 45, 46, 47, 50, 52, 55, 56, 58, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 94, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 1, [73, 69, 22], ⟨38, true, (179919/500000)⟩⟩, ⟨.polynomial 79, [10, 33, 54], ⟨18, true, (24487/50000)⟩⟩, ⟨.polynomial 100, [34, 19, 30], ⟨89, true, (250657/500000)⟩⟩, ⟨.polynomial 101, [33, 28, 17], ⟨249, true, (733201/1000000)⟩⟩, ⟨.polynomial 102, [70, 11, 33], ⟨258, true, (60179/125000)⟩⟩, ⟨.polynomial 103, [15, 70, 36], ⟨127, true, (369643/1000000)⟩⟩, ⟨.polynomial 81, [45, 13, 59], ⟨127, false, (241011/500000)⟩⟩, ⟨.polynomial 81, [46, 1, 60], ⟨278, false, (367297/1000000)⟩⟩]
def state26 : List Endpoint := [⟨278, false, (367297/1000000)⟩, ⟨127, false, (241011/500000)⟩, ⟨127, true, (369643/1000000)⟩, ⟨258, true, (60179/125000)⟩, ⟨249, true, (733201/1000000)⟩, ⟨89, true, (250657/500000)⟩, ⟨18, true, (24487/50000)⟩, ⟨38, true, (179919/500000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 104, [31, 26, 61], ⟨138, true, (398517/1000000)⟩⟩, ⟨.polynomial 82, [15, 30, 63], ⟨456, true, (89813/250000)⟩⟩, ⟨.polynomial 105, [25, 31, 41], ⟨146, true, (43213/100000)⟩⟩, ⟨.polynomial 86, [21, 18, 16, 76, 4], ⟨268, true, (48863/250000)⟩⟩, ⟨.polynomial 87, [17, 76, 47, 0, 50], ⟨126, true, (102669/1000000)⟩⟩, ⟨.polynomial 10, [46, 70, 9, 71, 57], ⟨489, true, (120181/1000000)⟩⟩, ⟨.polynomial 89, [90, 48, 85, 19, 59], ⟨129, true, (13667/125000)⟩⟩, ⟨.polynomial 13, [15, 70, 86, 76, 61], ⟨139, true, (132153/1000000)⟩⟩]
def state27 : List Endpoint := [⟨139, true, (132153/1000000)⟩, ⟨129, true, (13667/125000)⟩, ⟨489, true, (120181/1000000)⟩, ⟨126, true, (102669/1000000)⟩, ⟨268, true, (48863/250000)⟩, ⟨146, true, (43213/100000)⟩, ⟨456, true, (89813/250000)⟩, ⟨138, true, (398517/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 15, [21, 71, 1, 72, 57], ⟨189, true, (3141/25000)⟩⟩, ⟨.polynomial 106, [4, 38, 82, 6, 29], ⟨246, true, (2804/15625)⟩⟩, ⟨.polynomial 107, [48, 71, 12, 38, 10], ⟨147, true, (150063/1000000)⟩⟩, ⟨.polynomial 18, [18, 77, 46, 81, 55], ⟨48, true, (44019/250000)⟩⟩, ⟨.polynomial 108, [87, 78, 15, 82, 56], ⟨248, true, (30587/250000)⟩⟩, ⟨.polynomial 109, [83, 77, 12, 79, 57], ⟨148, true, (142233/1000000)⟩⟩, ⟨.polynomial 20, [18, 77, 7, 79, 62], ⟨149, true, (561/5000)⟩⟩, ⟨.polynomial 21, [49, 95, 83, 26, 89, 24, 71], ⟨237, true, (160287/1000000)⟩⟩]
def state28 : List Endpoint := [⟨237, true, (160287/1000000)⟩, ⟨149, true, (561/5000)⟩, ⟨148, true, (142233/1000000)⟩, ⟨248, true, (30587/250000)⟩, ⟨48, true, (44019/250000)⟩, ⟨147, true, (150063/1000000)⟩, ⟨246, true, (2804/15625)⟩, ⟨189, true, (3141/25000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨237, true, (160287/1000000)⟩, ⟨149, true, (561/5000)⟩, ⟨148, true, (142233/1000000)⟩, ⟨248, true, (30587/250000)⟩, ⟨48, true, (44019/250000)⟩, ⟨147, true, (150063/1000000)⟩, ⟨246, true, (2804/15625)⟩, ⟨189, true, (3141/25000)⟩, ⟨139, true, (132153/1000000)⟩, ⟨129, true, (13667/125000)⟩, ⟨489, true, (120181/1000000)⟩, ⟨126, true, (102669/1000000)⟩, ⟨268, true, (48863/250000)⟩, ⟨456, true, (89813/250000)⟩, ⟨127, false, (241011/500000)⟩, ⟨127, true, (369643/1000000)⟩, ⟨249, true, (733201/1000000)⟩, ⟨89, true, (250657/500000)⟩, ⟨18, true, (24487/50000)⟩, ⟨38, true, (179919/500000)⟩, ⟨25, true, (76909/200000)⟩, ⟨289, true, (2957/4000)⟩, ⟨128, true, (2957/4000)⟩, ⟨278, true, (127459/500000)⟩, ⟨179, true, (20391/200000)⟩, ⟨17, true, (30633/125000)⟩, ⟨168, false, (66657/125000)⟩, ⟨146, false, (569569/1000000)⟩, ⟨479, true, (179241/1000000)⟩, ⟨27, false, (98849/250000)⟩, ⟨378, true, (179827/1000000)⟩, ⟨56, true, (39709/200000)⟩, ⟨478, true, (2513/25000)⟩, ⟨467, true, (113283/1000000)⟩, ⟨29, true, (140927/1000000)⟩, ⟨279, true, (360827/1000000)⟩, ⟨358, false, (24015253219/55000000000)⟩, ⟨345, false, (227636094851/500000000000)⟩, ⟨289, false, (873249/1000000)⟩, ⟨128, false, (9129332585201/11000000000000)⟩, ⟨249, false, (873249/1000000)⟩, ⟨124, false, (861566765497/1000000000000)⟩, ⟨14, false, (366859/500000)⟩, ⟨38, false, (2990626471309/5500000000000)⟩, ⟨13, false, (151348781027/250000000000)⟩, ⟨35, false, (412553/500000)⟩, ⟨28, false, (5326035051149/11000000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨158, true, (592415186669/2200000000000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (67179100833/125000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 17, 18, 20, 21, 22, 23, 26, 28, 29, 31, 32, 33, 35, 37, 38, 40, 42, 43, 44, 45, 48, 49, 60, 61, 62, 63, 66, 67, 71, 73, 74, 75, 76, 77, 78, 80, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.polynomial 25, [2, 65, 22, 63, 3, 25, 41], ⟨78, true, (10041/62500)⟩⟩, ⟨.polynomial 92, [60, 0, 57, 20, 1, 61, 47], ⟨367, true, (130761/1000000)⟩⟩, ⟨.polynomial 28, [13, 1, 58, 20, 17, 62, 48], ⟨167, true, (49783/250000)⟩⟩, ⟨.polynomial 29, [59, 20, 38, 63, 58, 2, 49], ⟨679, true, (98227/500000)⟩⟩, ⟨.polynomial 93, [68, 27, 64, 4, 23, 60, 33], ⟨368, true, (36459/200000)⟩⟩, ⟨.polynomial 32, [29, 63, 56, 27, 13, 28, 43], ⟨137, true, (25633/200000)⟩⟩, ⟨.polynomial 110, [69, 27, 38, 40, 10, 41, 46], ⟨78, true, (83853/500000)⟩⟩, ⟨.polynomial 36, [27, 54, 64, 25, 72, 56, 46], ⟨57, true, (47123/250000)⟩⟩]
def state29 : List Endpoint := [⟨57, true, (47123/250000)⟩, ⟨78, true, (83853/500000)⟩, ⟨137, true, (25633/200000)⟩, ⟨368, true, (36459/200000)⟩, ⟨679, true, (98227/500000)⟩, ⟨167, true, (49783/250000)⟩, ⟨367, true, (130761/1000000)⟩, ⟨78, true, (10041/62500)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 96, [14, 55, 41, 30, 64, 10, 34], ⟨247, true, (106573/500000)⟩⟩, ⟨.polynomial 40, [11, 65, 31, 42, 12, 6, 50], ⟨678, true, (140831/1000000)⟩⟩, ⟨.polynomial 42, [11, 33, 19, 42, 26, 57, 51], ⟨789, true, (125097/1000000)⟩⟩, ⟨.polynomial 45, [75, 72, 9], ⟨37, true, (316761/1000000)⟩⟩, ⟨.polynomial 46, [76, 72, 7], ⟨38, true, (73659/200000)⟩⟩, ⟨.polynomial 49, [38, 6, 60], ⟨18, true, (50577/100000)⟩⟩, ⟨.polynomial 52, [5, 49, 42], ⟨249, true, (376607/500000)⟩⟩, ⟨.polynomial 56, [26, 71, 12], ⟨127, true, (394801/1000000)⟩⟩]
def state30 : List Endpoint := [⟨127, true, (394801/1000000)⟩, ⟨249, true, (376607/500000)⟩, ⟨18, true, (50577/100000)⟩, ⟨38, true, (73659/200000)⟩, ⟨37, true, (316761/1000000)⟩, ⟨789, true, (125097/1000000)⟩, ⟨678, true, (140831/1000000)⟩, ⟨247, true, (106573/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 111, [0, 39, 63], ⟨128, true, (742719/1000000)⟩⟩, ⟨.polynomial 57, [73, 72, 13], ⟨279, true, (191227/500000)⟩⟩, ⟨.polynomial 112, [41, 0, 7], ⟨289, true, (762469/1000000)⟩⟩, ⟨.polynomial 58, [71, 17, 67], ⟨356, true, (316761/1000000)⟩⟩, ⟨.polynomial 59, [14, 50, 67], ⟨138, true, (12531/31250)⟩⟩, ⟨.polynomial 61, [18, 68, 11], ⟨168, true, (432963/1000000)⟩⟩, ⟨.polynomial 62, [12, 18, 11], ⟨689, true, (231191/500000)⟩⟩, ⟨.polynomial 66, [11, 67], ⟨137, true, (64653/500000)⟩⟩]
def state31 : List Endpoint := [⟨137, true, (64653/500000)⟩, ⟨689, true, (231191/500000)⟩, ⟨168, true, (432963/1000000)⟩, ⟨138, true, (12531/31250)⟩, ⟨356, true, (316761/1000000)⟩, ⟨289, true, (762469/1000000)⟩, ⟨279, true, (191227/500000)⟩, ⟨128, true, (742719/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 113, [37, 51], ⟨145, true, (159233/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [71, 37, 85, 91, 88, 16, 57], ⟨467, true, (117521/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [71, 6, 57, 90, 30, 79, 76], ⟨468, true, (124893/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [72, 79, 19, 15, 31, 80, 77], ⟨478, true, (102363/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [71, 23, 88, 92, 90, 36, 35], ⟨169, true, (105279/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [71, 34, 54, 92, 16, 82, 8], ⟨378, true, (94171/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 6,8, false⟩, [72, 35, 55, 93, 90, 3, 8], ⟨678, true, (146743/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,1, true⟩, [71, 59, 13, 22, 72, 32], ⟨147, false, (246549/1000000)⟩⟩]
def state32 : List Endpoint := [⟨147, false, (246549/1000000)⟩, ⟨678, true, (146743/1000000)⟩, ⟨378, true, (94171/500000)⟩, ⟨169, true, (105279/1000000)⟩, ⟨478, true, (102363/1000000)⟩, ⟨468, true, (124893/1000000)⟩, ⟨467, true, (117521/1000000)⟩, ⟨145, true, (159233/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨147, false, (246549/1000000)⟩, ⟨678, true, (146743/1000000)⟩, ⟨378, true, (94171/500000)⟩, ⟨169, true, (105279/1000000)⟩, ⟨478, true, (102363/1000000)⟩, ⟨467, true, (117521/1000000)⟩, ⟨145, true, (159233/1000000)⟩, ⟨137, true, (64653/500000)⟩, ⟨689, true, (231191/500000)⟩, ⟨289, true, (762469/1000000)⟩, ⟨279, true, (191227/500000)⟩, ⟨128, true, (742719/1000000)⟩, ⟨127, true, (394801/1000000)⟩, ⟨249, true, (376607/500000)⟩, ⟨18, true, (50577/100000)⟩, ⟨789, true, (125097/1000000)⟩, ⟨247, true, (106573/500000)⟩, ⟨78, true, (83853/500000)⟩, ⟨679, true, (98227/500000)⟩, ⟨167, true, (49783/250000)⟩, ⟨149, true, (561/5000)⟩, ⟨148, true, (142233/1000000)⟩, ⟨248, true, (30587/250000)⟩, ⟨147, true, (150063/1000000)⟩, ⟨189, true, (3141/25000)⟩, ⟨129, true, (13667/125000)⟩, ⟨489, true, (120181/1000000)⟩, ⟨127, false, (241011/500000)⟩, ⟨278, true, (127459/500000)⟩, ⟨179, true, (20391/200000)⟩, ⟨479, true, (179241/1000000)⟩, ⟨358, false, (24015253219/55000000000)⟩, ⟨345, false, (227636094851/500000000000)⟩, ⟨289, false, (873249/1000000)⟩, ⟨128, false, (9129332585201/11000000000000)⟩, ⟨249, false, (873249/1000000)⟩, ⟨124, false, (861566765497/1000000000000)⟩, ⟨28, false, (5326035051149/11000000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨158, true, (592415186669/2200000000000)⟩, ⟨458, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (67179100833/125000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 6, 7, 8, 9, 13, 14, 15, 16, 17, 18, 21, 23, 25, 28, 29, 33, 34, 35, 37, 39, 41, 42, 46, 55, 56, 60, 68, 69, 70, 71, 72, 73, 78, 79, 81, 82, 85, 86, 87, 88, 92, 94, 95, 97, 99] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 4,9, true⟩, [35, 30, 10, 16, 35], ⟨479, false, (277649/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 1,8, false⟩, [36, 31, 11, 17, 35, 22, 25], ⟨178, false, (170919/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 8,9, true⟩, [37, 32, 12, 18, 35, 28], ⟨789, false, (112507/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 2,4, true⟩, [37, 41, 31, 15, 39, 25], ⟨247, false, (18561/62500)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 2,9, false⟩, [38, 42, 32, 16, 29, 37], ⟨279, false, (473593/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 4,9, false⟩, [39, 43, 33, 17, 18, 25, 31], ⟨479, true, (93913/500000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,8, false⟩, [1, 24, 49, 50, 34, 15], ⟨268, true, (39957/200000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 4,1, true⟩, [2, 25, 50, 51, 43, 7, 27], ⟨146, false, (68697/125000)⟩⟩]
def state33 : List Endpoint := [⟨146, false, (68697/125000)⟩, ⟨268, true, (39957/200000)⟩, ⟨479, true, (93913/500000)⟩, ⟨279, false, (473593/1000000)⟩, ⟨247, false, (18561/62500)⟩, ⟨789, false, (112507/500000)⟩, ⟨178, false, (170919/1000000)⟩, ⟨479, false, (277649/1000000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(2,7,9), 6, 4,9, true⟩, [3, 26, 51, 52, 43, 7], ⟨469, false, (58481/100000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 1,7, false⟩, [4, 27, 52, 53, 36, 38], ⟨167, false, (272691/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 1,8, false⟩, [5, 28, 53, 54, 44, 8, 34], ⟨168, false, (512879/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 8,9, true⟩, [6, 29, 54, 55, 44, 8], ⟨689, false, (287237/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 2,1, true⟩, [45, 20, 55, 5, 23, 37], ⟨126, true, (6507/62500)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [46, 28, 23, 41, 62, 27, 59], ⟨17, true, (273779/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,8, false⟩, [6, 33, 19, 37, 36, 25, 7], ⟨278, true, (34519/125000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 6,9, false⟩, [4, 16, 53, 34, 18, 3], ⟨679, false, (275817/1000000)⟩⟩]
def state34 : List Endpoint := [⟨679, false, (275817/1000000)⟩, ⟨278, true, (34519/125000)⟩, ⟨17, true, (273779/1000000)⟩, ⟨126, true, (6507/62500)⟩, ⟨689, false, (287237/500000)⟩, ⟨168, false, (512879/1000000)⟩, ⟨167, false, (272691/1000000)⟩, ⟨469, false, (58481/100000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 79, [2, 33, 54], ⟨18, true, (106897/200000)⟩⟩, ⟨.polynomial 114, [33, 29, 40], ⟨124, true, (75801/100000)⟩⟩, ⟨.polynomial 103, [5, 62, 37], ⟨127, true, (99061/250000)⟩⟩, ⟨.polynomial 81, [0, 4, 57], ⟨128, true, (191349/250000)⟩⟩, ⟨.polynomial 81, [54, 5, 58], ⟨127, false, (115197/250000)⟩⟩, ⟨.polynomial 81, [55, 2, 59], ⟨278, false, (42587/125000)⟩⟩, ⟨.polynomial 104, [29, 24, 60], ⟨138, true, (51331/125000)⟩⟩, ⟨.polynomial 105, [46, 28, 42], ⟨146, true, (116679/250000)⟩⟩]
def state35 : List Endpoint := [⟨146, true, (116679/250000)⟩, ⟨138, true, (51331/125000)⟩, ⟨278, false, (42587/125000)⟩, ⟨127, false, (115197/250000)⟩, ⟨128, true, (191349/250000)⟩, ⟨127, true, (99061/250000)⟩, ⟨124, true, (75801/100000)⟩, ⟨18, true, (106897/200000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨146, true, (116679/250000)⟩, ⟨138, true, (51331/125000)⟩, ⟨278, false, (42587/125000)⟩, ⟨127, false, (115197/250000)⟩, ⟨128, true, (191349/250000)⟩, ⟨127, true, (99061/250000)⟩, ⟨124, true, (75801/100000)⟩, ⟨18, true, (106897/200000)⟩, ⟨679, false, (275817/1000000)⟩, ⟨278, true, (34519/125000)⟩, ⟨126, true, (6507/62500)⟩, ⟨168, false, (512879/1000000)⟩, ⟨167, false, (272691/1000000)⟩, ⟨469, false, (58481/100000)⟩, ⟨479, true, (93913/500000)⟩, ⟨247, false, (18561/62500)⟩, ⟨169, true, (105279/1000000)⟩, ⟨478, true, (102363/1000000)⟩, ⟨467, true, (117521/1000000)⟩, ⟨145, true, (159233/1000000)⟩, ⟨247, true, (106573/500000)⟩, ⟨679, true, (98227/500000)⟩, ⟨129, true, (13667/125000)⟩, ⟨358, false, (24015253219/55000000000)⟩, ⟨345, false, (227636094851/500000000000)⟩, ⟨289, false, (873249/1000000)⟩, ⟨128, false, (9129332585201/11000000000000)⟩, ⟨249, false, (873249/1000000)⟩, ⟨124, false, (861566765497/1000000000000)⟩, ⟨28, false, (5326035051149/11000000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨158, true, (592415186669/2200000000000)⟩, ⟨458, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (67179100833/125000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨27, true, (279/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 18, 20, 27, 28, 29, 30, 40, 42, 49, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 115, [18, 14, 21], ⟨469, true, (501801/1000000)⟩⟩, ⟨.polynomial 84, [7, 37, 21, 11, 4], ⟨246, true, (100573/500000)⟩⟩, ⟨.polynomial 85, [8, 37, 0, 24, 29], ⟨126, true, (105911/1000000)⟩⟩, ⟨.polynomial 86, [0, 12, 7, 39, 6], ⟨268, true, (217951/1000000)⟩⟩, ⟨.polynomial 87, [8, 39, 26, 0, 29], ⟨126, true, (54401/500000)⟩⟩, ⟨.polynomial 11, [39, 37, 38, 24, 29], ⟨148, true, (14231/100000)⟩⟩, ⟨.polynomial 14, [12, 36, 11, 0, 32], ⟨147, true, (152883/1000000)⟩⟩, ⟨.polynomial 106, [2, 25, 43, 7, 19], ⟨246, true, (206061/1000000)⟩⟩]
def state36 : List Endpoint := [⟨246, true, (206061/1000000)⟩, ⟨147, true, (152883/1000000)⟩, ⟨148, true, (14231/100000)⟩, ⟨126, true, (54401/500000)⟩, ⟨268, true, (217951/1000000)⟩, ⟨126, true, (105911/1000000)⟩, ⟨246, true, (100573/500000)⟩, ⟨469, true, (501801/1000000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 116, [0, 24, 43, 8, 21], ⟨126, true, (22263/200000)⟩⟩, ⟨.polynomial 117, [45, 8, 44, 27, 17], ⟨246, true, (208823/1000000)⟩⟩, ⟨.polynomial 118, [49, 27, 48, 19, 25], ⟨78, true, (36529/200000)⟩⟩, ⟨.polynomial 119, [16, 29, 47, 4, 23], ⟨247, true, (55727/250000)⟩⟩, ⟨.polynomial 107, [0, 42, 17, 29, 14], ⟨147, true, (179899/1000000)⟩⟩, ⟨.polynomial 109, [46, 44, 14, 45, 36], ⟨148, true, (144817/1000000)⟩⟩, ⟨.polynomial 28, [5, 3, 50, 21, 19, 51, 43], ⟨167, true, (5519/25000)⟩⟩, ⟨.polynomial 96, [5, 45, 33, 19, 51, 1, 26], ⟨247, true, (239507/1000000)⟩⟩]
def state37 : List Endpoint := [⟨247, true, (239507/1000000)⟩, ⟨167, true, (5519/25000)⟩, ⟨148, true, (144817/1000000)⟩, ⟨147, true, (179899/1000000)⟩, ⟨247, true, (55727/250000)⟩, ⟨78, true, (36529/200000)⟩, ⟨246, true, (208823/1000000)⟩, ⟨126, true, (22263/200000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨247, true, (239507/1000000)⟩, ⟨167, true, (5519/25000)⟩, ⟨147, true, (179899/1000000)⟩, ⟨246, true, (208823/1000000)⟩, ⟨126, true, (22263/200000)⟩, ⟨467, true, (117521/1000000)⟩, ⟨124, false, (861566765497/1000000000000)⟩, ⟨267, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 3, 6, 7, 34, 44, 52] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.polynomial 120, [6, 0, 2], ⟨127, false, (442161/1000000)⟩⟩, ⟨.polynomial 60, [3, 6, 2], ⟨146, true, (25909/50000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,7, true⟩, [8, 0, 6, 5, 2, 1], ⟨267, false, (88157/1000000)⟩⟩]
def state38 : List Endpoint := [⟨267, false, (88157/1000000)⟩, ⟨146, true, (25909/50000)⟩, ⟨127, false, (442161/1000000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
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
    (hHQR : OrientHolds true (Bracket.eval W (1,7,8))) : False := by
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
  have hkept18 := retain_endpoints hstate17 retainChecked18
  have hstate18 := replayWithCorners_sound hs hx hr hkept18 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hkept23 := retain_endpoints hstate22 retainChecked23
  have hstate23 := replayWithCorners_sound hs hx hr hkept23 checked23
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
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hkept33 := retain_endpoints hstate32 retainChecked33
  have hstate33 := replayWithCorners_sound hs hx hr hkept33 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hkept36 := retain_endpoints hstate35 retainChecked36
  have hstate36 := replayWithCorners_sound hs hx hr hkept36 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hkept38 := retain_endpoints hstate37 retainChecked38
  have hstate38 := replayWithCorners_sound hs hx hr hkept38 checked38
  exact false_of_endpoints (index := areaIndex (2,6,7))
    (l := 10) (u := 0) (low := (93/1000)) (high := (88157/1000000))
    hstate38 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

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
    (hHQR : OrientHolds true (Bracket.eval W (1,7,8))) : False := by
  have hbox := BoundsRppmpmppp.bounds_hold p hc  hEHQ hACP hAEP hAPR hBHP hBPS hCFQ hCQS
  exact Stage0.excluded p hc hbox hEHQ hACP hAEP hAPR hBHP hBPS hCFQ hCQS hHQR

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionGood.Rppmpmpppp
