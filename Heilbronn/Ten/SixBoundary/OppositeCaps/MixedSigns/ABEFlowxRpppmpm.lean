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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABEFlowxBoundsRpppmp

/-! The scalar contradiction of the AB/EF route Rpppmpm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowx.Rpppmpm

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

def facts : List SFact := [Bracket.fact (2,5,6) true, Bracket.fact (0,4,7) true, Bracket.fact (7,9,4) false, Bracket.fact (6,9,3) false, Bracket.fact (4,6,0) false, Bracket.fact (7,2,5) false, Bracket.fact (6,8,9) true, Bracket.fact (1,6,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,7,9) true, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) false] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRpppmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-255046676917/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-106159932491/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((60836901729/687500000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-69972944137/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-5162749579/20000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((38123552801/2200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((529313722031/11000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((-117559243073/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-9815980949/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (3,5,6) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (3,7,9) true) := by
    apply Bracket.fact_intro (3,7,9) true
    have hl := p.domain.abs_clearance (a := 3) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 3 7 9 false
            [(-1,[8, 13]), (1,[2, 13]), (1,[9, 12]), (-1,[2, 9])] ((23401317857/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (3,7,9) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-19912292273/125000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-194260453411/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb12 := (Bracket.fact (4,6,9) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-1537022955361/11000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (5,6,8) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    apply Bracket.fact_intro (1,6,8) true
    have hl := p.domain.abs_clearance (a := 1) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((3903199571/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (1,6,8) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-39770838383/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (6,8,9) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  let tb19 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (4,6,0) false) :: (Bracket.fact (7,2,5) false) :: tb15
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨5, .central true, .hull 4, .hull 5, false, false⟩, ⟨0, .hull 4, .central false, .hull 3, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht15 (by rfl)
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
  have hf20 : SFact.Holds W (Bracket.fact (2,5,6) true) := by
    have hout : ¬ InTriangle (W 6) (V 5) (V 1) (V 4) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 5 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 5) (j := 1) (k := 4) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.2.1
      rw [← sarea_cycle (V 5) (V 1) (V 4)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 2 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,4,6)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (4,5,6)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (2,5,6) true
    change 0 < sarea (W 2) (W 5) (W 6)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb21 := (Bracket.fact (2,5,6) true) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  exact ht21

def seeds : List Endpoint := [⟨358, false, (2779603707/6875000000)⟩, ⟨349, false, (787056351047/1000000000000)⟩, ⟨134, false, (427912884013/500000000000)⟩, ⟨345, false, (53784332439/125000000000)⟩, ⟨289, false, (5348597909/6875000000)⟩, ⟨128, false, (19240418647/25000000000)⟩, ⟨259, false, (356809/500000)⟩, ⟨125, false, (126110871/156250000)⟩, ⟨249, false, (13032545921/15625000000)⟩, ⟨124, false, (862467927443/1000000000000)⟩, ⟨245, false, (67299825369/125000000000)⟩, ⟨239, false, (253961/500000)⟩, ⟨123, false, (345132999/781250000)⟩, ⟨58, false, (393746358137/500000000000)⟩, ⟨15, false, (117124227357/200000000000)⟩, ⟨49, false, (768748443613/1000000000000)⟩, ⟨14, false, (138063/200000)⟩, ⟨45, false, (303510717279/500000000000)⟩, ⟨38, false, (385473714229/687500000000)⟩, ⟨13, false, (117124227357/200000000000)⟩, ⟨35, false, (848339/1000000)⟩, ⟨34, false, (158415918749/200000000000)⟩, ⟨28, false, (182051047257/343750000000)⟩, ⟨12, false, (36709156881/100000000000)⟩, ⟨25, false, (17072426649/25000000000)⟩, ⟨24, false, (67464822417/100000000000)⟩, ⟨169, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (96478928871/1000000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (37819622361/137500000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (71067390703/500000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (887009203/1562500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (142411632181/250000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (125437916357/343750000000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (9453800377/15625000000)⟩, ⟨34, true, (214795258109/500000000000)⟩, ⟨29, true, (81516268681/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (310351336099/1000000000000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hbox : BoundsRpppmp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,5,8) false (2779603707/6875000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((2779603707/6875000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (787056351047/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((787056351047/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (427912884013/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((427912884013/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (53784332439/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((53784332439/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (5348597909/6875000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((5348597909/6875000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (19240418647/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((19240418647/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (356809/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((356809/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (126110871/156250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((126110871/156250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (13032545921/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((13032545921/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (862467927443/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((862467927443/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (67299825369/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((67299825369/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (253961/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((253961/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (345132999/781250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((345132999/781250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (393746358137/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((393746358137/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (117124227357/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((117124227357/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (768748443613/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((768748443613/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (138063/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((138063/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (303510717279/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((303510717279/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (385473714229/687500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((385473714229/687500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (117124227357/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((117124227357/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (848339/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((848339/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (158415918749/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((158415918749/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (182051047257/343750000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((182051047257/343750000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,1) true (36709156881/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 0 2 1 true
              [(1,[1, 5]), (-1,[0, 1])] ((36709156881/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (17072426649/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((17072426649/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (67464822417/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((67464822417/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,6,9) false (96478928871/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 5 6 9 true
              [(1,[6, 13]), (-1,[6]), (-1,[4, 13]), (-1,[7, 12]), (1,[4, 7]), (1,[12])] ((-96478928871/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (37819622361/137500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-37819622361/137500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (71067390703/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-71067390703/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (887009203/1562500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-887009203/1562500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (142411632181/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-142411632181/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (125437916357/343750000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-125437916357/343750000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (9453800377/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-9453800377/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (214795258109/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-214795258109/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,9) true (81516268681/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 0 2 9 false
              [(-1,[1, 13]), (1,[0, 1]), (-1,[0, 12])] ((-81516268681/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,4) true (310351336099/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-310351336099/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [[(1,[259]), (-1,[256]), (-1,[569]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (3,4,5) 7
def clause : Clause := [[(1,[345]), (-1,[347]), (-1,[457]), (-1,[357])]]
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
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [[(-1,[245, 269]), (1,[246, 259]), (-1,[249, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,4,1,6⟩
def clause : Clause := [[(-1,[34, 136]), (1,[13, 346]), (-1,[36, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,0,5,1,8⟩
def clause : Clause := [[(1,[35, 138]), (-1,[13, 358]), (-1,[38, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,0,2,1,7⟩
def clause : Clause := [[(-1,[24, 147]), (1,[14, 247]), (-1,[47, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨4,0,3,1,7⟩
def clause : Clause := [[(-1,[34, 147]), (1,[14, 347]), (-1,[47, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨4,0,3,7,8⟩
def clause : Clause := [[(-1,[34, 478]), (-1,[47, 348]), (1,[48, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨4,2,3,7,8⟩
def clause : Clause := [[(-1,[234, 478]), (-1,[247, 348]), (1,[248, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨4,3,6,7,8⟩
def clause : Clause := [[(-1,[346, 478]), (1,[347, 468]), (-1,[348, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨5,0,3,4,7⟩
def clause : Clause := [[(-1,[35, 457]), (-1,[45, 357]), (1,[57, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨5,3,4,1,7⟩
def clause : Clause := [[(1,[345, 157]), (-1,[135, 457]), (-1,[357, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 4 3 1 6 9
def clause : Clause := [[(-1,[136, 249]), (-1,[169, 234]), (1,[369, 124]), (-1,[139, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 9 0 3 1 6
def clause : Clause := [[(-1,[13, 269]), (-1,[136, 29]), (1,[16, 239]), (-1,[36, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 9 0 4 6 8
def clause : Clause := [[(1,[46, 289]), (-1,[468, 29]), (-1,[68, 249]), (-1,[48, 269])]]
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
def rel : Relation := Relation.six 3 5 4 1 6 7
def clause : Clause := [[(-1,[146, 357]), (1,[167, 345]), (-1,[467, 135]), (-1,[147, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (1,[569, 123]), (-1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 4 7 0 3 5 8
def clause : Clause := [[(-1,[35, 478]), (-1,[358, 47]), (1,[58, 347]), (-1,[38, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 5 7 2 3 4 9
def clause : Clause := [[(-1,[234, 579]), (1,[349, 257]), (-1,[249, 357]), (-1,[239, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (3,4,5,7)
def clause : Clause := [[(1,[345]), (-1,[357]), (-1,[347]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C40

namespace C41
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C41

namespace C42
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [[(1,[456]), (-1,[457]), (-1,[567]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨2,3,4,8,9⟩
def clause : Clause := [[(1,[234, 289]), (-1,[238, 249]), (-1,[239, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨2,4,1,6,9⟩
def clause : Clause := [[(-1,[124, 269]), (-1,[246, 129]), (1,[249, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨2,4,6,7,9⟩
def clause : Clause := [[(1,[246, 279]), (-1,[247, 269]), (-1,[249, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨4,2,3,5,8⟩
def clause : Clause := [[(-1,[234, 458]), (-1,[245, 348]), (1,[248, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.six 0 6 3 4 5 8
def clause : Clause := [[(-1,[345, 68]), (-1,[458, 36]), (1,[358, 46]), (-1,[348, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.six 2 6 3 5 1 8
def clause : Clause := [[(1,[135, 268]), (-1,[158, 236]), (-1,[138, 256]), (-1,[358, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.six 2 9 0 4 5 6
def clause : Clause := [[(-1,[45, 269]), (-1,[456, 29]), (1,[56, 249]), (-1,[46, 259])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.six 2 9 0 6 7 8
def clause : Clause := [[(1,[67, 289]), (-1,[678, 29]), (-1,[78, 269]), (-1,[68, 279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 3 7 2 4 5 9
def clause : Clause := [[(1,[245, 379]), (-1,[459, 237]), (-1,[259, 347]), (-1,[249, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 5 6 2 3 4 1
def clause : Clause := [[(-1,[234, 156]), (-1,[134, 256]), (1,[124, 356]), (-1,[123, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨4,2,1,6,7⟩
def clause : Clause := [[(-1,[124, 467]), (-1,[246, 147]), (1,[247, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨4,2,1,7,9⟩
def clause : Clause := [[(1,[124, 479]), (-1,[247, 149]), (-1,[249, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨1,0,4,5,9⟩
def clause : Clause := [[(-1,[14, 159]), (1,[15, 149]), (-1,[19, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨7,2,4,1,6⟩
def clause : Clause := [[(1,[247, 167]), (-1,[127, 467]), (-1,[267, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 2 6 0 4 1 9
def clause : Clause := [[(-1,[14, 269]), (-1,[149, 26]), (-1,[19, 246]), (1,[49, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 2 9 4 5 1 6
def clause : Clause := [[(-1,[145, 269]), (1,[156, 249]), (-1,[146, 259]), (-1,[456, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨3,5,1,7,8⟩
def clause : Clause := [[(-1,[135, 378]), (-1,[357, 138]), (1,[358, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨6,2,4,1,7⟩
def clause : Clause := [[(1,[246, 167]), (-1,[126, 467]), (-1,[267, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨6,2,4,1,9⟩
def clause : Clause := [[(-1,[246, 169]), (1,[126, 469]), (-1,[269, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 4 1 0 2 6 9
def clause : Clause := [[(-1,[26, 149]), (-1,[269, 14]), (1,[69, 124]), (-1,[29, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 1 6 0 3 4 8
def clause : Clause := [[(1,[34, 168]), (-1,[348, 16]), (-1,[48, 136]), (-1,[38, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 1 7 2 4 5 9
def clause : Clause := [[(-1,[245, 179]), (-1,[459, 127]), (-1,[259, 147]), (1,[249, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 6 9 0 3 4 8
def clause : Clause := [[(1,[34, 689]), (-1,[348, 69]), (-1,[48, 369]), (-1,[38, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.affine (0,2,4,1)
def clause : Clause := [[(-1,[24]), (-1,[14]), (1,[12]), (1,[124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.fan (2,7,9) 6
def clause : Clause := [[(1,[279]), (-1,[267]), (-1,[679]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.fan (2,8,9) 6
def clause : Clause := [[(1,[289]), (-1,[268]), (-1,[689]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨2,4,1,6,7⟩
def clause : Clause := [[(-1,[124, 267]), (1,[246, 127]), (-1,[247, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨2,6,7,8,9⟩
def clause : Clause := [[(-1,[267, 289]), (1,[268, 279]), (-1,[269, 278])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨7,2,4,1,9⟩
def clause : Clause := [[(-1,[247, 179]), (1,[127, 479]), (-1,[279, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.six 2 4 3 5 1 7
def clause : Clause := [[(-1,[135, 247]), (-1,[157, 234]), (1,[137, 245]), (-1,[357, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.six 2 7 3 1 6 9
def clause : Clause := [[(-1,[136, 279]), (-1,[169, 237]), (1,[369, 127]), (-1,[139, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.six 4 7 0 3 1 8
def clause : Clause := [[(-1,[13, 478]), (-1,[138, 47]), (1,[18, 347]), (-1,[38, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.supportPent (4,5,9,1,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C97

namespace C98
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.plucker ⟨2,1,6,7,9⟩
def clause : Clause := [[(1,[126, 279]), (-1,[127, 269]), (-1,[129, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.plucker ⟨4,2,5,1,8⟩
def clause : Clause := [[(1,[245, 148]), (-1,[124, 458]), (-1,[248, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.plucker ⟨4,3,1,6,7⟩
def clause : Clause := [[(-1,[134, 467]), (-1,[346, 147]), (1,[347, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.plucker ⟨1,0,5,8,9⟩
def clause : Clause := [[(1,[15, 189]), (-1,[18, 159]), (-1,[19, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.six 0 8 2 1 6 7
def clause : Clause := [[(-1,[126, 78]), (1,[167, 28]), (-1,[267, 18]), (-1,[127, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.six 2 7 4 5 1 9
def clause : Clause := [[(1,[145, 279]), (-1,[159, 247]), (-1,[149, 257]), (-1,[459, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.six 1 6 2 4 5 9
def clause : Clause := [[(-1,[245, 169]), (-1,[459, 126]), (-1,[259, 146]), (1,[249, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.six 6 7 4 5 1 9
def clause : Clause := [[(1,[145, 679]), (-1,[159, 467]), (-1,[149, 567]), (-1,[459, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.plucker ⟨2,3,6,7,9⟩
def clause : Clause := [[(1,[236, 279]), (-1,[237, 269]), (-1,[239, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.plucker ⟨2,1,6,7,8⟩
def clause : Clause := [[(-1,[126, 278]), (1,[127, 268]), (-1,[128, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.plucker ⟨6,2,1,7,9⟩
def clause : Clause := [[(1,[126, 679]), (-1,[267, 169]), (-1,[269, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.plucker ⟨7,2,4,6,9⟩
def clause : Clause := [[(1,[247, 679]), (-1,[267, 479]), (-1,[279, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.six 0 4 2 1 6 7
def clause : Clause := [[(-1,[126, 47]), (1,[167, 24]), (-1,[267, 14]), (-1,[127, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.six 2 4 3 5 1 6
def clause : Clause := [[(-1,[135, 246]), (-1,[156, 234]), (-1,[136, 245]), (1,[356, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.six 5 9 2 4 1 6
def clause : Clause := [[(1,[124, 569]), (-1,[146, 259]), (-1,[126, 459]), (-1,[246, 159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.six 1 6 2 3 4 8
def clause : Clause := [[(1,[234, 168]), (-1,[348, 126]), (-1,[248, 136]), (-1,[238, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.affine (2,4,5,9)
def clause : Clause := [[(-1,[245]), (-1,[259]), (1,[249]), (1,[459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C119

namespace C120
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.plucker ⟨2,3,4,7,9⟩
def clause : Clause := [[(-1,[234, 279]), (1,[237, 249]), (-1,[239, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.plucker ⟨4,2,3,1,6⟩
def clause : Clause := [[(-1,[234, 146]), (1,[124, 346]), (-1,[246, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.plucker ⟨6,3,4,1,9⟩
def clause : Clause := [[(-1,[346, 169]), (-1,[136, 469]), (1,[369, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.plucker ⟨7,2,3,5,9⟩
def clause : Clause := [[(-1,[237, 579]), (1,[257, 379]), (-1,[279, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.plucker ⟨7,2,5,6,9⟩
def clause : Clause := [[(-1,[257, 679]), (-1,[267, 579]), (1,[279, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.plucker ⟨7,2,1,6,9⟩
def clause : Clause := [[(1,[127, 679]), (-1,[267, 179]), (-1,[279, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.plucker ⟨7,4,1,6,9⟩
def clause : Clause := [[(-1,[147, 679]), (-1,[467, 179]), (1,[479, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.plucker ⟨7,5,1,6,9⟩
def clause : Clause := [[(1,[157, 679]), (-1,[567, 179]), (-1,[579, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.plucker ⟨9,2,5,1,7⟩
def clause : Clause := [[(1,[259, 179]), (-1,[129, 579]), (-1,[279, 159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.plucker ⟨9,2,5,6,7⟩
def clause : Clause := [[(-1,[259, 679]), (-1,[269, 579]), (1,[279, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.plucker ⟨9,3,5,6,7⟩
def clause : Clause := [[(1,[359, 679]), (-1,[369, 579]), (-1,[379, 569])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.plucker ⟨9,3,1,6,7⟩
def clause : Clause := [[(1,[139, 679]), (-1,[369, 179]), (-1,[379, 169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C132

namespace C133
def rel : Relation := Relation.six 2 4 3 5 1 9
def clause : Clause := [[(1,[135, 249]), (-1,[159, 234]), (-1,[139, 245]), (-1,[359, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C133

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C41.terms (by
      have h := p.upper_area.2
      norm_num [C41.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,5,9,1,6) true (by decide +kernel) (by decide +kernel),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel false (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel false (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel false (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel false (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel false (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel false (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel false (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel true (by decide) (by decide +kernel)),
    signed_clause hs C119.terms (by
      have h := p.upper_area.1
      norm_num [C119.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel false (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel false (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel true (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel false (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel false (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel true (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel true (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel false (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel true (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel false (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel true (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel false (by decide) (by decide +kernel)),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [16, 63, 35], ⟨17, false, (100863/200000)⟩⟩, ⟨.polynomial 1, [52, 48, 29], ⟨259, true, (141239/500000)⟩⟩, ⟨.polynomial 2, [5, 44, 41], ⟨347, false, (9771/40000)⟩⟩, ⟨.polynomial 3, [71, 63, 69, 65, 21], ⟨56, true, (160883/1000000)⟩⟩, ⟨.polynomial 4, [63, 57, 61, 58, 9], ⟨234, true, (14697/125000)⟩⟩, ⟨.polynomial 5, [60, 52, 57, 56, 11], ⟨246, true, (126803/1000000)⟩⟩, ⟨.polynomial 6, [74, 50, 71, 52, 27], ⟨358, true, (169313/1000000)⟩⟩, ⟨.polynomial 7, [76, 48, 73, 52, 26], ⟨346, true, (39671/250000)⟩⟩]
def state0 : List Endpoint := [⟨346, true, (39671/250000)⟩, ⟨358, true, (169313/1000000)⟩, ⟨246, true, (126803/1000000)⟩, ⟨234, true, (14697/125000)⟩, ⟨56, true, (160883/1000000)⟩, ⟨347, false, (9771/40000)⟩, ⟨259, true, (141239/500000)⟩, ⟨17, false, (100863/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [76, 49, 74, 51, 27], ⟨356, true, (46559/250000)⟩⟩, ⟨.polynomial 9, [76, 2, 74, 52, 29], ⟨138, true, (121191/500000)⟩⟩, ⟨.polynomial 10, [83, 45, 73, 64, 26], ⟨247, true, (135307/1000000)⟩⟩, ⟨.polynomial 11, [80, 46, 74, 56, 8], ⟨14, true, (380427/1000000)⟩⟩, ⟨.polynomial 11, [81, 47, 75, 57, 28], ⟨347, true, (67309/500000)⟩⟩, ⟨.polynomial 12, [82, 45, 76, 57, 10], ⟨48, true, (198959/1000000)⟩⟩, ⟨.polynomial 13, [9, 46, 3, 58, 11], ⟨248, true, (96277/1000000)⟩⟩, ⟨.polynomial 14, [60, 53, 59, 55, 18], ⟨148, true, (30769/200000)⟩⟩]
def state1 : List Endpoint := [⟨148, true, (30769/200000)⟩, ⟨248, true, (96277/1000000)⟩, ⟨48, true, (198959/1000000)⟩, ⟨347, true, (67309/500000)⟩, ⟨14, true, (380427/1000000)⟩, ⟨247, true, (135307/1000000)⟩, ⟨138, true, (121191/500000)⟩, ⟨356, true, (46559/250000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [8, 48, 60, 49, 13], ⟨468, true, (4791/50000)⟩⟩, ⟨.polynomial 16, [85, 56, 81, 59, 20], ⟨57, true, (191077/1000000)⟩⟩, ⟨.polynomial 17, [61, 57, 60, 58, 21], ⟨157, true, (153421/1000000)⟩⟩, ⟨.polynomial 18, [91, 53, 80, 73, 35], ⟨129, true, (4241/40000)⟩⟩, ⟨.polynomial 19, [87, 49, 81, 63, 34], ⟨139, true, (67229/500000)⟩⟩, ⟨.polynomial 20, [73, 50, 1, 58, 27], ⟨149, true, (5213/50000)⟩⟩, ⟨.polynomial 21, [63, 74, 48, 17, 1, 16, 31], ⟨369, true, (1341/12500)⟩⟩, ⟨.polynomial 22, [90, 70, 64, 93, 89, 3, 34], ⟨16, true, (25087/250000)⟩⟩]
def state2 : List Endpoint := [⟨16, true, (25087/250000)⟩, ⟨369, true, (1341/12500)⟩, ⟨149, true, (5213/50000)⟩, ⟨139, true, (67229/500000)⟩, ⟨129, true, (4241/40000)⟩, ⟨157, true, (153421/1000000)⟩, ⟨57, true, (191077/1000000)⟩, ⟨468, true, (4791/50000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [7, 94, 84, 76, 10, 71, 28], ⟨46, true, (15853/125000)⟩⟩, ⟨.polynomial 24, [13, 67, 60, 93, 88, 68, 28], ⟨17, true, (3357/10000)⟩⟩, ⟨.polynomial 25, [89, 19, 58, 94, 12, 68, 29], ⟨78, true, (210373/1000000)⟩⟩, ⟨.polynomial 26, [63, 69, 60, 70, 62, 18, 30], ⟨167, true, (27907/125000)⟩⟩, ⟨.polynomial 27, [79, 7, 75, 71, 26, 69, 40], ⟨569, true, (207279/1000000)⟩⟩, ⟨.polynomial 28, [97, 61, 22, 92, 94, 68, 26], ⟨58, true, (50129/125000)⟩⟩, ⟨.polynomial 29, [25, 57, 82, 72, 86, 69, 31], ⟨257, true, (4027/31250)⟩⟩, ⟨.polynomial 30, [102, 6, 25], ⟨24, true, (346627/1000000)⟩⟩]
def state3 : List Endpoint := [⟨24, true, (346627/1000000)⟩, ⟨257, true, (4027/31250)⟩, ⟨58, true, (50129/125000)⟩, ⟨569, true, (207279/1000000)⟩, ⟨167, true, (27907/125000)⟩, ⟨78, true, (210373/1000000)⟩, ⟨17, true, (3357/10000)⟩, ⟨46, true, (15853/125000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [98, 8, 73], ⟨13, true, (71587/250000)⟩⟩, ⟨.polynomial 32, [96, 15, 72], ⟨45, true, (377077/1000000)⟩⟩, ⟨.polynomial 33, [97, 8, 69], ⟨14, true, (5217/10000)⟩⟩, ⟨.polynomial 34, [93, 82, 12], ⟨239, true, (1833/6250)⟩⟩, ⟨.polynomial 35, [25, 5, 75], ⟨245, true, (357171/1000000)⟩⟩, ⟨.polynomial 36, [88, 84, 8], ⟨259, true, (393279/1000000)⟩⟩, ⟨.polynomial 37, [88, 87, 10], ⟨127, true, (51157/125000)⟩⟩, ⟨.polynomial 38, [26, 81, 78], ⟨345, true, (160309/500000)⟩⟩]
def state4 : List Endpoint := [⟨345, true, (160309/500000)⟩, ⟨127, true, (51157/125000)⟩, ⟨259, true, (393279/1000000)⟩, ⟨245, true, (357171/1000000)⟩, ⟨239, true, (1833/6250)⟩, ⟨14, true, (5217/10000)⟩, ⟨45, true, (377077/1000000)⟩, ⟨13, true, (71587/250000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [75, 73, 12], ⟨146, true, (51157/125000)⟩⟩, ⟨.polynomial 40, [6, 58], ⟨15, true, (26517/125000)⟩⟩, ⟨.polynomial 41, [2], ⟨135, false, (339691/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [67, 94, 39, 114, 112, 38, 3], ⟨346, true, (93859/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [68, 95, 40, 115, 109, 101, 37], ⟨368, true, (64361/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [67, 93, 105, 116, 108, 34, 77], ⟨467, true, (100429/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 0,1, true⟩, [67, 2, 21, 112, 13, 11], ⟨16, true, (53551/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [68, 3, 22, 113, 108, 26, 25], ⟨169, true, (631/6250)⟩⟩]
def state5 : List Endpoint := [⟨169, true, (631/6250)⟩, ⟨16, true, (53551/500000)⟩, ⟨467, true, (100429/1000000)⟩, ⟨368, true, (64361/500000)⟩, ⟨346, true, (93859/500000)⟩, ⟨135, false, (339691/500000)⟩, ⟨15, true, (26517/125000)⟩, ⟨146, true, (51157/125000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [67, 89, 1, 114, 34, 92, 32], ⟨468, true, (119489/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,7, true⟩, [68, 90, 2, 115, 31, 91, 30], ⟨567, true, (11817/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [69, 91, 3, 116, 20, 43, 80], ⟨568, true, (222903/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [69, 6, 111, 117, 119, 21], ⟨56, true, (267/1600)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [70, 7, 112, 118, 10, 95, 82], ⟨156, true, (56309/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [70, 92, 35, 116, 113, 4, 2], ⟨678, true, (3031/25000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 0,2, true⟩, [70, 89, 28, 117, 79, 77], ⟨27, false, (21693/40000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [71, 90, 29, 118, 23, 109], ⟨247, true, (70097/500000)⟩⟩]
def state6 : List Endpoint := [⟨247, true, (70097/500000)⟩, ⟨27, false, (21693/40000)⟩, ⟨678, true, (3031/25000)⟩, ⟨156, true, (56309/200000)⟩, ⟨56, true, (267/1600)⟩, ⟨568, true, (222903/1000000)⟩, ⟨567, true, (11817/100000)⟩, ⟨468, true, (119489/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def kept7 : List Endpoint := [⟨247, true, (70097/500000)⟩, ⟨27, false, (21693/40000)⟩, ⟨678, true, (3031/25000)⟩, ⟨156, true, (56309/200000)⟩, ⟨56, true, (267/1600)⟩, ⟨567, true, (11817/100000)⟩, ⟨468, true, (119489/1000000)⟩, ⟨169, true, (631/6250)⟩, ⟨467, true, (100429/1000000)⟩, ⟨368, true, (64361/500000)⟩, ⟨135, false, (339691/500000)⟩, ⟨146, true, (51157/125000)⟩, ⟨345, true, (160309/500000)⟩, ⟨127, true, (51157/125000)⟩, ⟨259, true, (393279/1000000)⟩, ⟨245, true, (357171/1000000)⟩, ⟨239, true, (1833/6250)⟩, ⟨14, true, (5217/10000)⟩, ⟨45, true, (377077/1000000)⟩, ⟨257, true, (4027/31250)⟩, ⟨167, true, (27907/125000)⟩, ⟨78, true, (210373/1000000)⟩, ⟨17, true, (3357/10000)⟩, ⟨46, true, (15853/125000)⟩, ⟨369, true, (1341/12500)⟩, ⟨149, true, (5213/50000)⟩, ⟨139, true, (67229/500000)⟩, ⟨129, true, (4241/40000)⟩, ⟨157, true, (153421/1000000)⟩, ⟨248, true, (96277/1000000)⟩, ⟨48, true, (198959/1000000)⟩, ⟨347, true, (67309/500000)⟩, ⟨138, true, (121191/500000)⟩, ⟨356, true, (46559/250000)⟩, ⟨246, true, (126803/1000000)⟩, ⟨234, true, (14697/125000)⟩, ⟨347, false, (9771/40000)⟩, ⟨17, false, (100863/200000)⟩, ⟨358, false, (2779603707/6875000000)⟩, ⟨349, false, (787056351047/1000000000000)⟩, ⟨134, false, (427912884013/500000000000)⟩, ⟨345, false, (53784332439/125000000000)⟩, ⟨289, false, (5348597909/6875000000)⟩, ⟨128, false, (19240418647/25000000000)⟩, ⟨259, false, (356809/500000)⟩, ⟨125, false, (126110871/156250000)⟩, ⟨249, false, (13032545921/15625000000)⟩, ⟨124, false, (862467927443/1000000000000)⟩, ⟨245, false, (67299825369/125000000000)⟩, ⟨123, false, (345132999/781250000)⟩, ⟨58, false, (393746358137/500000000000)⟩, ⟨15, false, (117124227357/200000000000)⟩, ⟨49, false, (768748443613/1000000000000)⟩, ⟨14, false, (138063/200000)⟩, ⟨45, false, (303510717279/500000000000)⟩, ⟨13, false, (117124227357/200000000000)⟩, ⟨35, false, (848339/1000000)⟩, ⟨34, false, (158415918749/200000000000)⟩, ⟨28, false, (182051047257/343750000000)⟩, ⟨12, false, (36709156881/100000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (37819622361/137500000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (71067390703/500000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (887009203/1562500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (142411632181/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (9453800377/15625000000)⟩, ⟨29, true, (81516268681/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked7 : references state6 [0, 1, 2, 3, 4, 6, 7, 8, 10, 11, 13, 15, 16, 17, 18, 19, 20, 21, 22, 25, 28, 29, 30, 31, 33, 34, 35, 36, 37, 41, 42, 43, 46, 47, 50, 51, 53, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 85, 86, 87, 88, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 106, 107, 108, 110, 113, 114, 116, 117, 119, 121, 122, 124, 126, 127, 128] = some kept7 := by decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 2,1, false⟩, [53, 64, 22, 83, 89, 47], ⟨127, false, (308777/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,9, false⟩, [54, 65, 23, 84, 88, 47, 28], ⟨279, false, (573099/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [55, 66, 24, 85, 86, 74, 34], ⟨378, true, (138183/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 4,9, false⟩, [50, 14, 78, 37, 80, 28], ⟨469, true, (344643/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [51, 15, 79, 38, 18, 69, 64], ⟨569, true, (235487/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [52, 69, 18, 5, 19, 70, 65], ⟨579, true, (125379/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [52, 2, 80, 40, 95, 23, 88], ⟨16, true, (140799/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [53, 3, 81, 41, 85, 34], ⟨126, true, (93499/1000000)⟩⟩]
def state7 : List Endpoint := [⟨126, true, (93499/1000000)⟩, ⟨16, true, (140799/1000000)⟩, ⟨579, true, (125379/1000000)⟩, ⟨569, true, (235487/1000000)⟩, ⟨469, true, (344643/1000000)⟩, ⟨378, true, (138183/1000000)⟩, ⟨279, false, (573099/1000000)⟩, ⟨127, false, (308777/500000)⟩] ++ kept7
theorem checked7 : replayWithCorners facts clauses kept7 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [53, 11, 0, 84, 43, 20, 81], ⟨346, true, (193187/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [53, 4, 83, 85, 24, 86], ⟨246, true, (13699/100000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,9, true⟩, [54, 5, 84, 86, 56, 75], ⟨469, false, (120913/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [52, 78, 81, 42, 97, 29], ⟨57, true, (53069/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [53, 79, 82, 43, 92, 2, 88], ⟨267, true, (25627/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [54, 80, 83, 44, 29, 90, 27], ⟨279, true, (205589/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [55, 81, 84, 45, 40, 39, 74], ⟨179, true, (52197/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [56, 82, 85, 46, 39, 11, 10], ⟨679, true, (39739/200000)⟩⟩]
def state8 : List Endpoint := [⟨679, true, (39739/200000)⟩, ⟨179, true, (52197/500000)⟩, ⟨279, true, (205589/500000)⟩, ⟨267, true, (25627/250000)⟩, ⟨57, true, (53069/250000)⟩, ⟨469, false, (120913/200000)⟩, ⟨246, true, (13699/100000)⟩, ⟨346, true, (193187/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 2,3, false⟩, [5, 0, 78, 24, 51, 96, 32], ⟨237, true, (134347/1000000)⟩⟩, ⟨.polynomial 42, [105, 40, 7], ⟨24, true, (178407/500000)⟩⟩, ⟨.polynomial 43, [103, 11, 87], ⟨13, true, (326799/1000000)⟩⟩, ⟨.polynomial 44, [104, 100, 28], ⟨38, true, (157361/500000)⟩⟩, ⟨.polynomial 45, [103, 8, 87], ⟨45, true, (99569/250000)⟩⟩, ⟨.polynomial 46, [101, 13, 90], ⟨123, true, (279499/1000000)⟩⟩, ⟨.polynomial 47, [22, 41, 89], ⟨245, true, (181029/500000)⟩⟩, ⟨.polynomial 1, [99, 97, 18], ⟨259, true, (421487/1000000)⟩⟩]
def state9 : List Endpoint := [⟨259, true, (421487/1000000)⟩, ⟨245, true, (181029/500000)⟩, ⟨123, true, (279499/1000000)⟩, ⟨45, true, (99569/250000)⟩, ⟨38, true, (157361/500000)⟩, ⟨13, true, (326799/1000000)⟩, ⟨24, true, (178407/500000)⟩, ⟨237, true, (134347/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 48, [91, 32, 29], ⟨456, true, (311599/1000000)⟩⟩, ⟨.polynomial 49, [89, 33, 45], ⟨146, true, (83337/200000)⟩⟩, ⟨.polynomial 50, [34, 88, 10], ⟨469, true, (98031/250000)⟩⟩, ⟨.polynomial 51, [106, 104, 43, 56, 69], ⟨234, true, (23851/200000)⟩⟩, ⟨.polynomial 5, [5, 102, 105, 104, 72], ⟨246, true, (137627/1000000)⟩⟩, ⟨.polynomial 52, [107, 103, 0, 56, 75], ⟨126, true, (759/8000)⟩⟩, ⟨.polynomial 53, [30, 104, 107, 17, 28], ⟨246, true, (146883/1000000)⟩⟩, ⟨.polynomial 6, [117, 103, 11, 43, 88], ⟨358, true, (6201/31250)⟩⟩]
def state10 : List Endpoint := [⟨358, true, (6201/31250)⟩, ⟨246, true, (146883/1000000)⟩, ⟨126, true, (759/8000)⟩, ⟨246, true, (137627/1000000)⟩, ⟨234, true, (23851/200000)⟩, ⟨469, true, (98031/250000)⟩, ⟨146, true, (83337/200000)⟩, ⟨456, true, (311599/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def kept11 : List Endpoint := [⟨358, true, (6201/31250)⟩, ⟨246, true, (146883/1000000)⟩, ⟨126, true, (759/8000)⟩, ⟨234, true, (23851/200000)⟩, ⟨469, true, (98031/250000)⟩, ⟨146, true, (83337/200000)⟩, ⟨456, true, (311599/1000000)⟩, ⟨259, true, (421487/1000000)⟩, ⟨245, true, (181029/500000)⟩, ⟨123, true, (279499/1000000)⟩, ⟨45, true, (99569/250000)⟩, ⟨38, true, (157361/500000)⟩, ⟨13, true, (326799/1000000)⟩, ⟨24, true, (178407/500000)⟩, ⟨237, true, (134347/1000000)⟩, ⟨179, true, (52197/500000)⟩, ⟨279, true, (205589/500000)⟩, ⟨267, true, (25627/250000)⟩, ⟨346, true, (193187/1000000)⟩, ⟨16, true, (140799/1000000)⟩, ⟨579, true, (125379/1000000)⟩, ⟨378, true, (138183/1000000)⟩, ⟨127, false, (308777/500000)⟩, ⟨27, false, (21693/40000)⟩, ⟨678, true, (3031/25000)⟩, ⟨156, true, (56309/200000)⟩, ⟨56, true, (267/1600)⟩, ⟨468, true, (119489/1000000)⟩, ⟨169, true, (631/6250)⟩, ⟨467, true, (100429/1000000)⟩, ⟨135, false, (339691/500000)⟩, ⟨345, true, (160309/500000)⟩, ⟨239, true, (1833/6250)⟩, ⟨14, true, (5217/10000)⟩, ⟨78, true, (210373/1000000)⟩, ⟨149, true, (5213/50000)⟩, ⟨157, true, (153421/1000000)⟩, ⟨48, true, (198959/1000000)⟩, ⟨347, true, (67309/500000)⟩, ⟨356, true, (46559/250000)⟩, ⟨347, false, (9771/40000)⟩, ⟨17, false, (100863/200000)⟩, ⟨358, false, (2779603707/6875000000)⟩, ⟨349, false, (787056351047/1000000000000)⟩, ⟨134, false, (427912884013/500000000000)⟩, ⟨345, false, (53784332439/125000000000)⟩, ⟨289, false, (5348597909/6875000000)⟩, ⟨128, false, (19240418647/25000000000)⟩, ⟨249, false, (13032545921/15625000000)⟩, ⟨124, false, (862467927443/1000000000000)⟩, ⟨245, false, (67299825369/125000000000)⟩, ⟨123, false, (345132999/781250000)⟩, ⟨58, false, (393746358137/500000000000)⟩, ⟨15, false, (117124227357/200000000000)⟩, ⟨49, false, (768748443613/1000000000000)⟩, ⟨14, false, (138063/200000)⟩, ⟨45, false, (303510717279/500000000000)⟩, ⟨13, false, (117124227357/200000000000)⟩, ⟨35, false, (848339/1000000)⟩, ⟨34, false, (158415918749/200000000000)⟩, ⟨28, false, (182051047257/343750000000)⟩, ⟨12, false, (36709156881/100000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (37819622361/137500000000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (71067390703/500000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (887009203/1562500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (142411632181/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (9453800377/15625000000)⟩, ⟨29, true, (81516268681/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked11 : references state10 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 23, 25, 26, 29, 31, 33, 34, 35, 36, 38, 39, 40, 42, 44, 48, 49, 53, 57, 60, 62, 63, 65, 68, 69, 70, 71, 72, 73, 74, 75, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111, 112, 113, 114, 115, 117, 118, 119, 120, 121] = some kept11 := by decide +kernel

def steps11 : List Step := [⟨.polynomial 9, [12, 0, 11, 72, 58], ⟨138, true, (287043/1000000)⟩⟩, ⟨.polynomial 10, [14, 66, 84, 79, 56], ⟨247, true, (70783/500000)⟩⟩, ⟨.polynomial 54, [5, 69, 10, 75, 47], ⟨248, true, (104031/1000000)⟩⟩, ⟨.polynomial 16, [88, 71, 13, 74, 48], ⟨57, true, (108429/500000)⟩⟩, ⟨.polynomial 18, [92, 39, 86, 82, 59], ⟨129, true, (53771/500000)⟩⟩, ⟨.polynomial 19, [17, 67, 87, 77, 58], ⟨139, true, (142049/1000000)⟩⟩, ⟨.polynomial 55, [80, 68, 0, 75, 36], ⟨149, true, (6731/62500)⟩⟩, ⟨.polynomial 56, [38, 88, 74, 91, 80, 33, 49], ⟨46, true, (133527/1000000)⟩⟩]
def state11 : List Endpoint := [⟨46, true, (133527/1000000)⟩, ⟨149, true, (6731/62500)⟩, ⟨139, true, (142049/1000000)⟩, ⟨129, true, (53771/500000)⟩, ⟨57, true, (108429/500000)⟩, ⟨248, true, (104031/1000000)⟩, ⟨247, true, (70783/500000)⟩, ⟨138, true, (287043/1000000)⟩] ++ kept11
theorem checked11 : replayWithCorners facts clauses kept11 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 21, [78, 85, 36, 11, 2, 9, 57], ⟨369, true, (22597/200000)⟩⟩, ⟨.polynomial 57, [72, 89, 8, 85, 9, 11, 39], ⟨268, true, (20931/200000)⟩⟩, ⟨.polynomial 58, [20, 85, 16, 96, 2, 17, 58], ⟨56, true, (43197/250000)⟩⟩, ⟨.polynomial 59, [35, 97, 45, 86, 92, 27, 57], ⟨67, true, (99707/1000000)⟩⟩, ⟨.polynomial 24, [53, 57, 45, 83, 95, 84, 97], ⟨147, false, (38239/200000)⟩⟩, ⟨.polynomial 24, [46, 84, 78, 98, 96, 85, 58], ⟨17, true, (73247/200000)⟩⟩, ⟨.polynomial 25, [97, 14, 78, 99, 51, 85, 59], ⟨78, true, (216667/1000000)⟩⟩, ⟨.polynomial 26, [20, 86, 44, 87, 80, 54, 60], ⟨167, true, (262817/1000000)⟩⟩]
def state12 : List Endpoint := [⟨167, true, (262817/1000000)⟩, ⟨78, true, (216667/1000000)⟩, ⟨17, true, (73247/200000)⟩, ⟨147, false, (38239/200000)⟩, ⟨67, true, (99707/1000000)⟩, ⟨56, true, (43197/250000)⟩, ⟨268, true, (20931/200000)⟩, ⟨369, true, (22597/200000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 27, [92, 10, 91, 88, 23, 86, 67], ⟨569, true, (238141/1000000)⟩⟩, ⟨.polynomial 60, [83, 31, 24, 55, 94, 88, 67], ⟨379, true, (24847/100000)⟩⟩, ⟨.polynomial 28, [103, 82, 18, 101, 29, 86, 58], ⟨58, true, (212859/500000)⟩⟩, ⟨.polynomial 61, [22, 44, 93, 95, 28, 25, 68], ⟨356, true, (100667/500000)⟩⟩, ⟨.polynomial 29, [23, 40, 97, 91, 52, 88, 63], ⟨257, true, (16957/125000)⟩⟩, ⟨.polynomial 30, [108, 13, 22], ⟨24, true, (37341/100000)⟩⟩, ⟨.polynomial 32, [105, 18, 90], ⟨45, true, (201429/500000)⟩⟩, ⟨.polynomial 33, [106, 9, 88], ⟨14, true, (110447/200000)⟩⟩]
def state13 : List Endpoint := [⟨14, true, (110447/200000)⟩, ⟨45, true, (201429/500000)⟩, ⟨24, true, (37341/100000)⟩, ⟨257, true, (16957/125000)⟩, ⟨356, true, (100667/500000)⟩, ⟨58, true, (212859/500000)⟩, ⟨379, true, (24847/100000)⟩, ⟨569, true, (238141/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 34, [104, 99, 15], ⟨239, true, (59797/200000)⟩⟩, ⟨.polynomial 36, [101, 100, 8], ⟨259, true, (424141/1000000)⟩⟩, ⟨.polynomial 37, [48, 43, 10], ⟨126, false, (252229/1000000)⟩⟩, ⟨.polynomial 37, [29, 44, 11], ⟨127, true, (2301/5000)⟩⟩, ⟨.polynomial 39, [93, 57, 12], ⟨146, true, (228123/500000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [52, 46, 17, 116, 40, 108, 50], ⟨368, true, (142657/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [90, 20, 111, 117, 113, 28, 94], ⟨467, true, (12691/125000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [90, 49, 23, 115, 113, 25, 24], ⟨169, true, (51497/500000)⟩⟩]
def state14 : List Endpoint := [⟨169, true, (51497/500000)⟩, ⟨467, true, (12691/125000)⟩, ⟨368, true, (142657/1000000)⟩, ⟨146, true, (228123/500000)⟩, ⟨127, true, (2301/5000)⟩, ⟨126, false, (252229/1000000)⟩, ⟨259, true, (424141/1000000)⟩, ⟨239, true, (59797/200000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 5,7, true⟩, [89, 102, 51, 116, 28, 103, 68], ⟨567, true, (15283/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [90, 103, 52, 117, 14, 33, 96], ⟨568, true, (246693/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [90, 102, 30, 117, 115, 61, 0], ⟨678, true, (12601/100000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [90, 100, 21, 118, 13, 113], ⟨247, true, (71901/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,9, false⟩, [91, 101, 22, 119, 122, 84, 31], ⟨279, false, (286447/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [92, 102, 23, 120, 48, 110, 36], ⟨378, true, (37253/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [89, 108, 40, 118, 54, 20, 53], ⟨679, true, (199919/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [88, 10, 41, 40, 13, 105, 101], ⟨569, true, (268173/1000000)⟩⟩]
def state15 : List Endpoint := [⟨569, true, (268173/1000000)⟩, ⟨679, true, (199919/1000000)⟩, ⟨378, true, (37253/250000)⟩, ⟨279, false, (286447/500000)⟩, ⟨247, true, (71901/500000)⟩, ⟨678, true, (12601/100000)⟩, ⟨568, true, (246693/1000000)⟩, ⟨567, true, (15283/125000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def kept16 : List Endpoint := [⟨569, true, (268173/1000000)⟩, ⟨679, true, (199919/1000000)⟩, ⟨378, true, (37253/250000)⟩, ⟨279, false, (286447/500000)⟩, ⟨247, true, (71901/500000)⟩, ⟨678, true, (12601/100000)⟩, ⟨567, true, (15283/125000)⟩, ⟨169, true, (51497/500000)⟩, ⟨467, true, (12691/125000)⟩, ⟨368, true, (142657/1000000)⟩, ⟨146, true, (228123/500000)⟩, ⟨127, true, (2301/5000)⟩, ⟨126, false, (252229/1000000)⟩, ⟨259, true, (424141/1000000)⟩, ⟨239, true, (59797/200000)⟩, ⟨14, true, (110447/200000)⟩, ⟨45, true, (201429/500000)⟩, ⟨257, true, (16957/125000)⟩, ⟨356, true, (100667/500000)⟩, ⟨167, true, (262817/1000000)⟩, ⟨78, true, (216667/1000000)⟩, ⟨147, false, (38239/200000)⟩, ⟨56, true, (43197/250000)⟩, ⟨369, true, (22597/200000)⟩, ⟨149, true, (6731/62500)⟩, ⟨129, true, (53771/500000)⟩, ⟨248, true, (104031/1000000)⟩, ⟨246, true, (146883/1000000)⟩, ⟨469, true, (98031/250000)⟩, ⟨267, true, (25627/250000)⟩, ⟨127, false, (308777/500000)⟩, ⟨27, false, (21693/40000)⟩, ⟨135, false, (339691/500000)⟩, ⟨345, true, (160309/500000)⟩, ⟨157, true, (153421/1000000)⟩, ⟨48, true, (198959/1000000)⟩, ⟨347, true, (67309/500000)⟩, ⟨347, false, (9771/40000)⟩, ⟨17, false, (100863/200000)⟩, ⟨358, false, (2779603707/6875000000)⟩, ⟨349, false, (787056351047/1000000000000)⟩, ⟨134, false, (427912884013/500000000000)⟩, ⟨345, false, (53784332439/125000000000)⟩, ⟨289, false, (5348597909/6875000000)⟩, ⟨128, false, (19240418647/25000000000)⟩, ⟨249, false, (13032545921/15625000000)⟩, ⟨124, false, (862467927443/1000000000000)⟩, ⟨245, false, (67299825369/125000000000)⟩, ⟨58, false, (393746358137/500000000000)⟩, ⟨15, false, (117124227357/200000000000)⟩, ⟨49, false, (768748443613/1000000000000)⟩, ⟨14, false, (138063/200000)⟩, ⟨13, false, (117124227357/200000000000)⟩, ⟨35, false, (848339/1000000)⟩, ⟨34, false, (158415918749/200000000000)⟩, ⟨28, false, (182051047257/343750000000)⟩, ⟨12, false, (36709156881/100000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (37819622361/137500000000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (71067390703/500000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (887009203/1562500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (142411632181/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (9453800377/15625000000)⟩, ⟨29, true, (81516268681/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked16 : references state15 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 24, 25, 27, 29, 31, 33, 35, 37, 41, 44, 57, 62, 63, 70, 71, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept16 := by decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [46, 60, 11, 4, 13, 61, 57], ⟨579, true, (64353/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [46, 29, 71, 28, 84, 16, 78], ⟨16, true, (36051/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [47, 30, 72, 29, 75, 27], ⟨126, true, (96319/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,9, false⟩, [33, 22, 32, 0, 28, 6], ⟨269, false, (108069/500000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,4, false⟩, [7, 5, 74, 33, 8, 76], ⟨246, true, (147521/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 4,1, true⟩, [8, 6, 75, 34, 51, 26, 29], ⟨146, false, (579907/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [48, 69, 72, 42, 86, 22], ⟨57, true, (27231/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [49, 70, 73, 43, 82, 2, 78], ⟨267, true, (6549/62500)⟩⟩]
def state16 : List Endpoint := [⟨267, true, (6549/62500)⟩, ⟨57, true, (27231/125000)⟩, ⟨146, false, (579907/1000000)⟩, ⟨246, true, (147521/1000000)⟩, ⟨269, false, (108069/500000)⟩, ⟨126, true, (96319/1000000)⟩, ⟨16, true, (36051/250000)⟩, ⟨579, true, (64353/500000)⟩] ++ kept16
theorem checked16 : replayWithCorners facts clauses kept16 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [50, 71, 74, 44, 22, 80, 21], ⟨279, true, (2647/6250)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [51, 72, 75, 45, 32, 37, 9], ⟨679, true, (221871/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [4, 29, 18, 70, 83, 5], ⟨247, true, (145161/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, false⟩, [5, 30, 19, 71, 57, 23], ⟨127, false, (306803/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,9, false⟩, [6, 31, 20, 72, 57, 37, 8], ⟨279, false, (570127/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 1,6, true⟩, [7, 32, 21, 73, 7], ⟨167, false, (385379/1000000)⟩⟩, ⟨.polynomial 43, [93, 12, 79], ⟨13, true, (82551/250000)⟩⟩, ⟨.polynomial 44, [94, 91, 24], ⟨38, true, (328657/1000000)⟩⟩]
def state17 : List Endpoint := [⟨38, true, (328657/1000000)⟩, ⟨13, true, (82551/250000)⟩, ⟨167, false, (385379/1000000)⟩, ⟨279, false, (570127/1000000)⟩, ⟨127, false, (306803/500000)⟩, ⟨247, true, (145161/1000000)⟩, ⟨679, true, (221871/1000000)⟩, ⟨279, true, (2647/6250)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 45, [94, 9, 79], ⟨45, true, (50481/125000)⟩⟩, ⟨.polynomial 46, [92, 14, 82], ⟨123, true, (282319/1000000)⟩⟩, ⟨.polynomial 47, [7, 35, 81], ⟨245, true, (373817/1000000)⟩⟩, ⟨.polynomial 62, [14, 16, 29], ⟨124, true, (350043/500000)⟩⟩, ⟨.polynomial 1, [91, 90, 20], ⟨259, true, (454173/1000000)⟩⟩, ⟨.polynomial 63, [18, 13, 40], ⟨127, true, (5799/12500)⟩⟩, ⟨.polynomial 48, [85, 30, 28], ⟨456, true, (39599/125000)⟩⟩, ⟨.polynomial 49, [83, 31, 42], ⟨146, true, (91469/200000)⟩⟩]
def state18 : List Endpoint := [⟨146, true, (91469/200000)⟩, ⟨456, true, (39599/125000)⟩, ⟨127, true, (5799/12500)⟩, ⟨259, true, (454173/1000000)⟩, ⟨124, true, (350043/500000)⟩, ⟨245, true, (373817/1000000)⟩, ⟨123, true, (282319/1000000)⟩, ⟨45, true, (50481/125000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 51, [98, 96, 38, 50, 67], ⟨234, true, (122941/1000000)⟩⟩, ⟨.polynomial 53, [14, 95, 97, 17, 12], ⟨246, true, (151229/1000000)⟩⟩, ⟨.polynomial 6, [106, 94, 10, 59, 80], ⟨358, true, (204073/1000000)⟩⟩, ⟨.polynomial 9, [12, 0, 11, 94, 80], ⟨138, true, (299361/1000000)⟩⟩, ⟨.polynomial 54, [3, 90, 9, 96, 70], ⟨248, true, (107369/1000000)⟩⟩, ⟨.polynomial 64, [9, 37, 3, 89, 23], ⟨247, true, (146821/1000000)⟩⟩, ⟨.polynomial 65, [0, 54, 102, 90, 76], ⟨479, true, (93167/1000000)⟩⟩, ⟨.polynomial 16, [111, 94, 14, 97, 73], ⟨57, true, (109031/500000)⟩⟩]
def state19 : List Endpoint := [⟨57, true, (109031/500000)⟩, ⟨479, true, (93167/1000000)⟩, ⟨247, true, (146821/1000000)⟩, ⟨248, true, (107369/1000000)⟩, ⟨138, true, (299361/1000000)⟩, ⟨358, true, (204073/1000000)⟩, ⟨246, true, (151229/1000000)⟩, ⟨234, true, (122941/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 18, [115, 56, 109, 12, 83], ⟨129, true, (4353/40000)⟩⟩, ⟨.polynomial 19, [18, 90, 110, 100, 82], ⟨139, true, (14259/100000)⟩⟩, ⟨.polynomial 66, [49, 91, 111, 98, 83], ⟨149, true, (110269/1000000)⟩⟩, ⟨.polynomial 67, [13, 43, 27, 95, 21], ⟨247, true, (73753/500000)⟩⟩, ⟨.polynomial 56, [69, 112, 98, 115, 104, 58, 75], ⟨46, true, (134887/1000000)⟩⟩, ⟨.polynomial 21, [102, 109, 44, 12, 3, 11, 83], ⟨369, true, (114517/1000000)⟩⟩, ⟨.polynomial 68, [53, 108, 3, 120, 115, 12, 88], ⟨126, true, (49221/500000)⟩⟩, ⟨.polynomial 57, [97, 114, 11, 110, 12, 0, 71], ⟨268, true, (541/5000)⟩⟩]
def state20 : List Endpoint := [⟨268, true, (541/5000)⟩, ⟨126, true, (49221/500000)⟩, ⟨369, true, (114517/1000000)⟩, ⟨46, true, (134887/1000000)⟩, ⟨247, true, (73753/500000)⟩, ⟨149, true, (110269/1000000)⟩, ⟨139, true, (14259/100000)⟩, ⟨129, true, (4353/40000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨268, true, (541/5000)⟩, ⟨126, true, (49221/500000)⟩, ⟨369, true, (114517/1000000)⟩, ⟨46, true, (134887/1000000)⟩, ⟨247, true, (73753/500000)⟩, ⟨149, true, (110269/1000000)⟩, ⟨139, true, (14259/100000)⟩, ⟨129, true, (4353/40000)⟩, ⟨57, true, (109031/500000)⟩, ⟨479, true, (93167/1000000)⟩, ⟨248, true, (107369/1000000)⟩, ⟨138, true, (299361/1000000)⟩, ⟨246, true, (151229/1000000)⟩, ⟨234, true, (122941/1000000)⟩, ⟨146, true, (91469/200000)⟩, ⟨456, true, (39599/125000)⟩, ⟨259, true, (454173/1000000)⟩, ⟨123, true, (282319/1000000)⟩, ⟨45, true, (50481/125000)⟩, ⟨38, true, (328657/1000000)⟩, ⟨279, false, (570127/1000000)⟩, ⟨127, false, (306803/500000)⟩, ⟨679, true, (221871/1000000)⟩, ⟨279, true, (2647/6250)⟩, ⟨267, true, (6549/62500)⟩, ⟨16, true, (36051/250000)⟩, ⟨579, true, (64353/500000)⟩, ⟨378, true, (37253/250000)⟩, ⟨678, true, (12601/100000)⟩, ⟨467, true, (12691/125000)⟩, ⟨239, true, (59797/200000)⟩, ⟨14, true, (110447/200000)⟩, ⟨356, true, (100667/500000)⟩, ⟨78, true, (216667/1000000)⟩, ⟨27, false, (21693/40000)⟩, ⟨135, false, (339691/500000)⟩, ⟨345, true, (160309/500000)⟩, ⟨157, true, (153421/1000000)⟩, ⟨48, true, (198959/1000000)⟩, ⟨347, true, (67309/500000)⟩, ⟨347, false, (9771/40000)⟩, ⟨17, false, (100863/200000)⟩, ⟨358, false, (2779603707/6875000000)⟩, ⟨349, false, (787056351047/1000000000000)⟩, ⟨134, false, (427912884013/500000000000)⟩, ⟨345, false, (53784332439/125000000000)⟩, ⟨289, false, (5348597909/6875000000)⟩, ⟨128, false, (19240418647/25000000000)⟩, ⟨249, false, (13032545921/15625000000)⟩, ⟨124, false, (862467927443/1000000000000)⟩, ⟨245, false, (67299825369/125000000000)⟩, ⟨58, false, (393746358137/500000000000)⟩, ⟨15, false, (117124227357/200000000000)⟩, ⟨14, false, (138063/200000)⟩, ⟨13, false, (117124227357/200000000000)⟩, ⟨35, false, (848339/1000000)⟩, ⟨34, false, (158415918749/200000000000)⟩, ⟨28, false, (182051047257/343750000000)⟩, ⟨12, false, (36709156881/100000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (37819622361/137500000000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (71067390703/500000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (887009203/1562500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (142411632181/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (9453800377/15625000000)⟩, ⟨29, true, (81516268681/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 15, 16, 17, 19, 22, 23, 24, 27, 28, 30, 31, 32, 38, 39, 42, 45, 48, 54, 55, 58, 60, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 58, [18, 72, 15, 82, 3, 16, 48], ⟨56, true, (90199/500000)⟩⟩, ⟨.polynomial 59, [29, 83, 34, 73, 78, 24, 47], ⟨67, true, (51467/500000)⟩⟩, ⟨.polynomial 69, [68, 74, 16, 18, 17, 9, 50], ⟨156, true, (306213/1000000)⟩⟩, ⟨.polynomial 24, [44, 48, 34, 71, 82, 72, 84], ⟨147, false, (93251/500000)⟩⟩, ⟨.polynomial 24, [35, 72, 66, 85, 83, 73, 49], ⟨17, true, (74567/200000)⟩⟩, ⟨.polynomial 26, [19, 73, 34, 74, 67, 37, 50], ⟨167, true, (276319/1000000)⟩⟩, ⟨.polynomial 61, [19, 3, 77, 79, 23, 21, 55], ⟨356, true, (52193/250000)⟩⟩, ⟨.polynomial 29, [20, 33, 81, 75, 37, 72, 50], ⟨257, true, (137437/1000000)⟩⟩]
def state21 : List Endpoint := [⟨257, true, (137437/1000000)⟩, ⟨356, true, (52193/250000)⟩, ⟨167, true, (276319/1000000)⟩, ⟨17, true, (74567/200000)⟩, ⟨147, false, (93251/500000)⟩, ⟨156, true, (306213/1000000)⟩, ⟨67, true, (51467/500000)⟩, ⟨56, true, (90199/500000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 32, [87, 16, 73], ⟨45, true, (202031/500000)⟩⟩, ⟨.polynomial 33, [88, 4, 71], ⟨14, true, (111767/200000)⟩⟩, ⟨.polynomial 34, [86, 82, 12], ⟨239, true, (300517/1000000)⟩⟩, ⟨.polynomial 70, [23, 12, 25], ⟨124, true, (88377/125000)⟩⟩, ⟨.polynomial 71, [16, 60, 35], ⟨479, false, (263057/1000000)⟩⟩, ⟨.polynomial 37, [34, 37, 7], ⟨126, false, (232503/1000000)⟩⟩, ⟨.polynomial 37, [15, 38, 8], ⟨127, true, (95909/200000)⟩⟩, ⟨.polynomial 39, [77, 44, 9], ⟨146, true, (470847/1000000)⟩⟩]
def state22 : List Endpoint := [⟨146, true, (470847/1000000)⟩, ⟨127, true, (95909/200000)⟩, ⟨126, false, (232503/1000000)⟩, ⟨479, false, (263057/1000000)⟩, ⟨124, true, (88377/125000)⟩, ⟨239, true, (300517/1000000)⟩, ⟨14, true, (111767/200000)⟩, ⟨45, true, (202031/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 72, [45, 25, 38], ⟨469, true, (208283/500000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [51, 41, 15, 100, 36, 92, 44], ⟨368, true, (148137/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [75, 18, 95, 101, 97, 22, 79], ⟨467, true, (102571/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [74, 12, 18, 99, 97, 25, 78], ⟨169, true, (20709/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,7, true⟩, [74, 87, 45, 100, 28, 88, 57], ⟨567, true, (24491/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [74, 83, 16, 100, 40, 91, 32], ⟨378, true, (152549/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [71, 6, 23, 34, 38, 85, 81], ⟨569, true, (11607/40000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [72, 85, 8, 27, 97, 28], ⟨479, true, (93693/1000000)⟩⟩]
def state23 : List Endpoint := [⟨479, true, (93693/1000000)⟩, ⟨569, true, (11607/40000)⟩, ⟨378, true, (152549/1000000)⟩, ⟨567, true, (24491/200000)⟩, ⟨169, true, (20709/200000)⟩, ⟨467, true, (102571/1000000)⟩, ⟨368, true, (148137/1000000)⟩, ⟨469, true, (208283/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [73, 86, 9, 28, 40, 87, 83], ⟨579, true, (26389/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [73, 8, 97, 37, 109, 15, 103], ⟨16, true, (7247/50000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [74, 9, 98, 38, 14, 33], ⟨126, true, (98563/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,9, false⟩, [48, 21, 51, 0, 34, 47], ⟨269, false, (39489/200000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,4, false⟩, [48, 50, 100, 52, 32, 102], ⟨246, true, (37903/250000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 4,1, true⟩, [49, 51, 101, 53, 78, 25, 34], ⟨146, false, (35839/62500)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 4,9, true⟩, [50, 52, 102, 54, 78, 17], ⟨469, false, (14691/25000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [76, 96, 99, 70, 112, 22], ⟨57, true, (218109/1000000)⟩⟩]
def state24 : List Endpoint := [⟨57, true, (218109/1000000)⟩, ⟨469, false, (14691/25000)⟩, ⟨146, false, (35839/62500)⟩, ⟨246, true, (37903/250000)⟩, ⟨269, false, (39489/200000)⟩, ⟨126, true, (98563/1000000)⟩, ⟨16, true, (7247/50000)⟩, ⟨579, true, (26389/200000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨57, true, (218109/1000000)⟩, ⟨469, false, (14691/25000)⟩, ⟨146, false, (35839/62500)⟩, ⟨246, true, (37903/250000)⟩, ⟨269, false, (39489/200000)⟩, ⟨126, true, (98563/1000000)⟩, ⟨16, true, (7247/50000)⟩, ⟨579, true, (26389/200000)⟩, ⟨479, true, (93693/1000000)⟩, ⟨569, true, (11607/40000)⟩, ⟨378, true, (152549/1000000)⟩, ⟨567, true, (24491/200000)⟩, ⟨169, true, (20709/200000)⟩, ⟨467, true, (102571/1000000)⟩, ⟨368, true, (148137/1000000)⟩, ⟨469, true, (208283/500000)⟩, ⟨127, true, (95909/200000)⟩, ⟨126, false, (232503/1000000)⟩, ⟨124, true, (88377/125000)⟩, ⟨239, true, (300517/1000000)⟩, ⟨14, true, (111767/200000)⟩, ⟨257, true, (137437/1000000)⟩, ⟨356, true, (52193/250000)⟩, ⟨167, true, (276319/1000000)⟩, ⟨56, true, (90199/500000)⟩, ⟨369, true, (114517/1000000)⟩, ⟨149, true, (110269/1000000)⟩, ⟨139, true, (14259/100000)⟩, ⟨129, true, (4353/40000)⟩, ⟨248, true, (107369/1000000)⟩, ⟨259, true, (454173/1000000)⟩, ⟨135, false, (339691/500000)⟩, ⟨345, true, (160309/500000)⟩, ⟨48, true, (198959/1000000)⟩, ⟨347, true, (67309/500000)⟩, ⟨347, false, (9771/40000)⟩, ⟨17, false, (100863/200000)⟩, ⟨358, false, (2779603707/6875000000)⟩, ⟨349, false, (787056351047/1000000000000)⟩, ⟨134, false, (427912884013/500000000000)⟩, ⟨345, false, (53784332439/125000000000)⟩, ⟨128, false, (19240418647/25000000000)⟩, ⟨249, false, (13032545921/15625000000)⟩, ⟨124, false, (862467927443/1000000000000)⟩, ⟨245, false, (67299825369/125000000000)⟩, ⟨58, false, (393746358137/500000000000)⟩, ⟨15, false, (117124227357/200000000000)⟩, ⟨14, false, (138063/200000)⟩, ⟨13, false, (117124227357/200000000000)⟩, ⟨35, false, (848339/1000000)⟩, ⟨34, false, (158415918749/200000000000)⟩, ⟨28, false, (182051047257/343750000000)⟩, ⟨12, false, (36709156881/100000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (37819622361/137500000000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (71067390703/500000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (887009203/1562500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (142411632181/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (9453800377/15625000000)⟩, ⟨29, true, (81516268681/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 20, 21, 22, 24, 25, 26, 31, 34, 37, 38, 39, 42, 48, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [40, 59, 62, 34, 70, 3, 67], ⟨267, true, (26417/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [41, 60, 63, 35, 20, 69, 31], ⟨279, true, (216819/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [42, 61, 64, 36, 29, 28, 55], ⟨179, true, (2149/20000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [43, 62, 65, 37, 28, 18, 12], ⟨679, true, (234759/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [6, 27, 17, 60, 22, 7], ⟨247, true, (9441/62500)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, false⟩, [7, 28, 18, 61, 48, 22], ⟨127, false, (24241/40000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,9, false⟩, [8, 29, 19, 62, 48, 34, 10], ⟨279, false, (562169/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, false⟩, [9, 30, 20, 63, 46, 68], ⟨137, false, (548857/1000000)⟩⟩]
def state25 : List Endpoint := [⟨137, false, (548857/1000000)⟩, ⟨279, false, (562169/1000000)⟩, ⟨127, false, (24241/40000)⟩, ⟨247, true, (9441/62500)⟩, ⟨679, true, (234759/1000000)⟩, ⟨179, true, (2149/20000)⟩, ⟨279, true, (216819/500000)⟩, ⟨267, true, (26417/250000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 1,6, true⟩, [10, 31, 21, 64, 10], ⟨167, false, (377853/1000000)⟩⟩, ⟨.polynomial 43, [83, 15, 70], ⟨13, true, (16547/50000)⟩⟩, ⟨.polynomial 44, [84, 81, 24], ⟨38, true, (334137/1000000)⟩⟩, ⟨.polynomial 45, [84, 11, 70], ⟨45, true, (404109/1000000)⟩⟩, ⟨.polynomial 46, [82, 17, 73], ⟨123, true, (284563/1000000)⟩⟩, ⟨.polynomial 47, [8, 34, 72], ⟨245, true, (381493/1000000)⟩⟩, ⟨.polynomial 73, [9, 30, 70], ⟨124, true, (723601/1000000)⟩⟩, ⟨.polynomial 1, [82, 81, 24], ⟨259, true, (19047/40000)⟩⟩]
def state26 : List Endpoint := [⟨259, true, (19047/40000)⟩, ⟨124, true, (723601/1000000)⟩, ⟨245, true, (381493/1000000)⟩, ⟨123, true, (284563/1000000)⟩, ⟨45, true, (404109/1000000)⟩, ⟨38, true, (334137/1000000)⟩, ⟨13, true, (16547/50000)⟩, ⟨167, false, (377853/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 63, [21, 15, 39], ⟨127, true, (9611/20000)⟩⟩, ⟨.polynomial 48, [76, 30, 28], ⟨456, true, (159013/500000)⟩⟩, ⟨.polynomial 49, [74, 31, 41], ⟨146, true, (47189/100000)⟩⟩, ⟨.polynomial 50, [32, 27, 15], ⟨469, true, (431023/1000000)⟩⟩, ⟨.polynomial 4, [7, 49, 89, 5, 61], ⟨234, true, (63569/500000)⟩⟩, ⟨.polynomial 52, [6, 87, 24, 49, 63], ⟨126, true, (50231/500000)⟩⟩, ⟨.polynomial 53, [17, 88, 90, 21, 15], ⟨246, true, (38859/250000)⟩⟩, ⟨.polynomial 6, [98, 87, 12, 55, 73], ⟨358, true, (206291/1000000)⟩⟩]
def state27 : List Endpoint := [⟨358, true, (206291/1000000)⟩, ⟨246, true, (38859/250000)⟩, ⟨126, true, (50231/500000)⟩, ⟨234, true, (63569/500000)⟩, ⟨469, true, (431023/1000000)⟩, ⟨146, true, (47189/100000)⟩, ⟨456, true, (159013/500000)⟩, ⟨127, true, (9611/20000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 9, [14, 0, 13, 87, 73], ⟨138, true, (30407/100000)⟩⟩, ⟨.polynomial 74, [88, 35, 87, 0, 17], ⟨358, true, (26163/125000)⟩⟩, ⟨.polynomial 54, [5, 84, 12, 90, 66], ⟨248, true, (6871/62500)⟩⟩, ⟨.polynomial 64, [12, 40, 4, 83, 29], ⟨247, true, (154643/1000000)⟩⟩, ⟨.polynomial 65, [0, 54, 96, 84, 71], ⟨479, true, (18921/200000)⟩⟩, ⟨.polynomial 16, [104, 88, 17, 91, 69], ⟨57, true, (218119/1000000)⟩⟩, ⟨.polynomial 18, [108, 56, 102, 15, 77], ⟨129, true, (112339/1000000)⟩⟩, ⟨.polynomial 19, [21, 84, 103, 94, 77], ⟨139, true, (71353/500000)⟩⟩]
def state28 : List Endpoint := [⟨139, true, (71353/500000)⟩, ⟨129, true, (112339/1000000)⟩, ⟨57, true, (218119/1000000)⟩, ⟨479, true, (18921/200000)⟩, ⟨247, true, (154643/1000000)⟩, ⟨248, true, (6871/62500)⟩, ⟨358, true, (26163/125000)⟩, ⟨138, true, (30407/100000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 66, [52, 85, 104, 92, 78], ⟨149, true, (55659/500000)⟩⟩, ⟨.polynomial 75, [11, 46, 32, 14, 24], ⟨246, true, (39809/250000)⟩⟩, ⟨.polynomial 76, [0, 46, 100, 15, 35], ⟨126, true, (102739/1000000)⟩⟩, ⟨.polynomial 67, [18, 48, 34, 91, 26], ⟨247, true, (19557/125000)⟩⟩, ⟨.polynomial 56, [68, 107, 94, 110, 100, 60, 73], ⟨46, true, (136637/1000000)⟩⟩, ⟨.polynomial 21, [98, 105, 49, 16, 5, 3, 80], ⟨369, true, (23289/200000)⟩⟩, ⟨.polynomial 57, [92, 108, 13, 105, 12, 3, 69], ⟨268, true, (110927/1000000)⟩⟩, ⟨.polynomial 58, [27, 105, 21, 115, 2, 23, 81], ⟨56, true, (7409/40000)⟩⟩]
def state29 : List Endpoint := [⟨56, true, (7409/40000)⟩, ⟨268, true, (110927/1000000)⟩, ⟨369, true, (23289/200000)⟩, ⟨46, true, (136637/1000000)⟩, ⟨247, true, (19557/125000)⟩, ⟨126, true, (102739/1000000)⟩, ⟨246, true, (39809/250000)⟩, ⟨149, true, (55659/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨56, true, (7409/40000)⟩, ⟨268, true, (110927/1000000)⟩, ⟨369, true, (23289/200000)⟩, ⟨46, true, (136637/1000000)⟩, ⟨247, true, (19557/125000)⟩, ⟨126, true, (102739/1000000)⟩, ⟨246, true, (39809/250000)⟩, ⟨149, true, (55659/500000)⟩, ⟨139, true, (71353/500000)⟩, ⟨129, true, (112339/1000000)⟩, ⟨57, true, (218119/1000000)⟩, ⟨479, true, (18921/200000)⟩, ⟨248, true, (6871/62500)⟩, ⟨358, true, (26163/125000)⟩, ⟨138, true, (30407/100000)⟩, ⟨234, true, (63569/500000)⟩, ⟨469, true, (431023/1000000)⟩, ⟨146, true, (47189/100000)⟩, ⟨456, true, (159013/500000)⟩, ⟨127, true, (9611/20000)⟩, ⟨259, true, (19047/40000)⟩, ⟨245, true, (381493/1000000)⟩, ⟨123, true, (284563/1000000)⟩, ⟨38, true, (334137/1000000)⟩, ⟨279, false, (562169/1000000)⟩, ⟨127, false, (24241/40000)⟩, ⟨679, true, (234759/1000000)⟩, ⟨179, true, (2149/20000)⟩, ⟨279, true, (216819/500000)⟩, ⟨267, true, (26417/250000)⟩, ⟨16, true, (7247/50000)⟩, ⟨579, true, (26389/200000)⟩, ⟨467, true, (102571/1000000)⟩, ⟨239, true, (300517/1000000)⟩, ⟨14, true, (111767/200000)⟩, ⟨356, true, (52193/250000)⟩, ⟨48, true, (198959/1000000)⟩, ⟨347, false, (9771/40000)⟩, ⟨17, false, (100863/200000)⟩, ⟨358, false, (2779603707/6875000000)⟩, ⟨349, false, (787056351047/1000000000000)⟩, ⟨134, false, (427912884013/500000000000)⟩, ⟨345, false, (53784332439/125000000000)⟩, ⟨128, false, (19240418647/25000000000)⟩, ⟨249, false, (13032545921/15625000000)⟩, ⟨124, false, (862467927443/1000000000000)⟩, ⟨245, false, (67299825369/125000000000)⟩, ⟨58, false, (393746358137/500000000000)⟩, ⟨15, false, (117124227357/200000000000)⟩, ⟨14, false, (138063/200000)⟩, ⟨13, false, (117124227357/200000000000)⟩, ⟨35, false, (848339/1000000)⟩, ⟨34, false, (158415918749/200000000000)⟩, ⟨28, false, (182051047257/343750000000)⟩, ⟨12, false, (36709156881/100000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (37819622361/137500000000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (71067390703/500000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (887009203/1562500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (142411632181/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (9453800377/15625000000)⟩, ⟨29, true, (81516268681/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 19, 20, 21, 22, 23, 24, 26, 27, 29, 33, 34, 36, 37, 38, 39, 46, 47, 53, 59, 60, 62, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 69, [62, 68, 17, 20, 18, 9, 44], ⟨156, true, (328081/1000000)⟩⟩, ⟨.polynomial 24, [39, 43, 35, 65, 76, 66, 78], ⟨147, false, (185487/1000000)⟩⟩, ⟨.polynomial 24, [36, 66, 60, 79, 77, 67, 44], ⟨17, true, (187131/500000)⟩⟩, ⟨.polynomial 26, [20, 67, 35, 68, 61, 38, 45], ⟨167, true, (141223/500000)⟩⟩, ⟨.polynomial 77, [83, 11, 72, 38, 82, 21, 49], ⟨69, true, (20183/125000)⟩⟩, ⟨.polynomial 28, [82, 62, 18, 80, 28, 66, 52], ⟨347, true, (135631/1000000)⟩⟩, ⟨.polynomial 61, [21, 5, 73, 75, 28, 24, 51], ⟨356, true, (214717/1000000)⟩⟩, ⟨.polynomial 29, [22, 38, 77, 71, 40, 68, 47], ⟨257, true, (138827/1000000)⟩⟩]
def state30 : List Endpoint := [⟨257, true, (138827/1000000)⟩, ⟨356, true, (214717/1000000)⟩, ⟨347, true, (135631/1000000)⟩, ⟨69, true, (20183/125000)⟩, ⟨167, true, (141223/500000)⟩, ⟨17, true, (187131/500000)⟩, ⟨147, false, (185487/1000000)⟩, ⟨156, true, (328081/1000000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 78, [74, 38, 44, 71, 31, 25, 60], ⟨168, true, (239443/1000000)⟩⟩, ⟨.polynomial 79, [30, 36, 68, 28, 29, 67, 53], ⟨157, true, (7791/50000)⟩⟩, ⟨.polynomial 80, [76, 5, 46, 12, 33, 26, 62], ⟨689, true, (230033/1000000)⟩⟩, ⟨.polynomial 81, [65, 45, 56], ⟨24, false, (26829/40000)⟩⟩, ⟨.polynomial 82, [91, 85, 13], ⟨28, true, (296927/1000000)⟩⟩, ⟨.polynomial 32, [88, 23, 74], ⟨45, true, (404119/1000000)⟩⟩, ⟨.polynomial 33, [89, 11, 72], ⟨14, true, (280131/500000)⟩⟩, ⟨.polynomial 83, [87, 20, 78], ⟨123, true, (288739/1000000)⟩⟩]
def state31 : List Endpoint := [⟨123, true, (288739/1000000)⟩, ⟨14, true, (280131/500000)⟩, ⟨45, true, (404119/1000000)⟩, ⟨28, true, (296927/1000000)⟩, ⟨24, false, (26829/40000)⟩, ⟨689, true, (230033/1000000)⟩, ⟨157, true, (7791/50000)⟩, ⟨168, true, (239443/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 34, [88, 84, 18], ⟨239, true, (60489/200000)⟩⟩, ⟨.polynomial 70, [23, 22, 34], ⟨124, true, (146773/200000)⟩⟩, ⟨.polynomial 71, [22, 62, 46], ⟨479, false, (243989/1000000)⟩⟩, ⟨.polynomial 37, [44, 48, 15], ⟨126, false, (217911/1000000)⟩⟩, ⟨.polynomial 37, [25, 49, 16], ⟨127, true, (490853/1000000)⟩⟩, ⟨.polynomial 84, [26, 22, 12], ⟨128, true, (453109/1000000)⟩⟩, ⟨.polynomial 85, [23, 90, 11], ⟨289, true, (10849/25000)⟩⟩, ⟨.polynomial 39, [81, 55, 19], ⟨146, true, (478017/1000000)⟩⟩]
def state32 : List Endpoint := [⟨146, true, (478017/1000000)⟩, ⟨289, true, (10849/25000)⟩, ⟨128, true, (453109/1000000)⟩, ⟨127, true, (490853/1000000)⟩, ⟨126, false, (217911/1000000)⟩, ⟨479, false, (243989/1000000)⟩, ⟨124, true, (146773/200000)⟩, ⟨239, true, (60489/200000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 72, [56, 35, 50], ⟨469, true, (86387/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [13, 31, 28, 104, 48, 96, 91], ⟨368, true, (18781/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [79, 27, 99, 105, 101, 30, 83], ⟨467, true, (104143/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [78, 20, 27, 103, 101, 35, 82], ⟨169, true, (25963/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,7, true⟩, [78, 91, 58, 104, 38, 92, 18], ⟨567, true, (24569/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,8, false⟩, [78, 87, 26, 104, 16, 41, 7], ⟨278, true, (2267/12500)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [79, 88, 27, 105, 53, 96, 44], ⟨378, true, (153921/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [76, 7, 36, 37, 51, 90, 86], ⟨569, true, (76343/250000)⟩⟩]
def state33 : List Endpoint := [⟨569, true, (76343/250000)⟩, ⟨378, true, (153921/1000000)⟩, ⟨278, true, (2267/12500)⟩, ⟨567, true, (24569/200000)⟩, ⟨169, true, (25963/250000)⟩, ⟨467, true, (104143/1000000)⟩, ⟨368, true, (18781/125000)⟩, ⟨469, true, (86387/200000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [77, 90, 11, 36, 102, 39], ⟨479, true, (95027/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [78, 91, 12, 37, 53, 92, 88], ⟨579, true, (134317/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [78, 9, 102, 40, 114, 19, 108], ⟨16, true, (145099/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [79, 10, 103, 41, 17, 44], ⟨126, true, (12909/125000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,9, false⟩, [61, 32, 65, 0, 45, 60], ⟨269, false, (91277/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [62, 33, 66, 1, 52, 104, 31], ⟨346, true, (102871/500000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,8, false⟩, [62, 64, 106, 67, 8, 15], ⟨268, true, (111571/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 4,1, true⟩, [63, 65, 107, 68, 84, 37, 46], ⟨146, false, (283719/500000)⟩⟩]
def state34 : List Endpoint := [⟨146, false, (283719/500000)⟩, ⟨268, true, (111571/1000000)⟩, ⟨346, true, (102871/500000)⟩, ⟨269, false, (91277/500000)⟩, ⟨126, true, (12909/125000)⟩, ⟨16, true, (145099/1000000)⟩, ⟨579, true, (134317/1000000)⟩, ⟨479, true, (95027/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨146, false, (283719/500000)⟩, ⟨268, true, (111571/1000000)⟩, ⟨346, true, (102871/500000)⟩, ⟨269, false, (91277/500000)⟩, ⟨126, true, (12909/125000)⟩, ⟨16, true, (145099/1000000)⟩, ⟨579, true, (134317/1000000)⟩, ⟨479, true, (95027/1000000)⟩, ⟨569, true, (76343/250000)⟩, ⟨378, true, (153921/1000000)⟩, ⟨278, true, (2267/12500)⟩, ⟨567, true, (24569/200000)⟩, ⟨169, true, (25963/250000)⟩, ⟨467, true, (104143/1000000)⟩, ⟨368, true, (18781/125000)⟩, ⟨469, true, (86387/200000)⟩, ⟨127, true, (490853/1000000)⟩, ⟨126, false, (217911/1000000)⟩, ⟨479, false, (243989/1000000)⟩, ⟨124, true, (146773/200000)⟩, ⟨239, true, (60489/200000)⟩, ⟨123, true, (288739/1000000)⟩, ⟨14, true, (280131/500000)⟩, ⟨45, true, (404119/1000000)⟩, ⟨689, true, (230033/1000000)⟩, ⟨157, true, (7791/50000)⟩, ⟨257, true, (138827/1000000)⟩, ⟨356, true, (214717/1000000)⟩, ⟨347, true, (135631/1000000)⟩, ⟨167, true, (141223/500000)⟩, ⟨56, true, (7409/40000)⟩, ⟨369, true, (23289/200000)⟩, ⟨46, true, (136637/1000000)⟩, ⟨246, true, (39809/250000)⟩, ⟨149, true, (55659/500000)⟩, ⟨139, true, (71353/500000)⟩, ⟨129, true, (112339/1000000)⟩, ⟨248, true, (6871/62500)⟩, ⟨358, true, (26163/125000)⟩, ⟨234, true, (63569/500000)⟩, ⟨259, true, (19047/40000)⟩, ⟨279, false, (562169/1000000)⟩, ⟨679, true, (234759/1000000)⟩, ⟨267, true, (26417/250000)⟩, ⟨347, false, (9771/40000)⟩, ⟨358, false, (2779603707/6875000000)⟩, ⟨349, false, (787056351047/1000000000000)⟩, ⟨134, false, (427912884013/500000000000)⟩, ⟨345, false, (53784332439/125000000000)⟩, ⟨128, false, (19240418647/25000000000)⟩, ⟨249, false, (13032545921/15625000000)⟩, ⟨124, false, (862467927443/1000000000000)⟩, ⟨245, false, (67299825369/125000000000)⟩, ⟨15, false, (117124227357/200000000000)⟩, ⟨14, false, (138063/200000)⟩, ⟨13, false, (117124227357/200000000000)⟩, ⟨35, false, (848339/1000000)⟩, ⟨34, false, (158415918749/200000000000)⟩, ⟨28, false, (182051047257/343750000000)⟩, ⟨12, false, (36709156881/100000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (37819622361/137500000000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (71067390703/500000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (887009203/1562500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (142411632181/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (9453800377/15625000000)⟩, ⟨29, true, (81516268681/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 19, 20, 21, 22, 23, 24, 25, 26, 29, 30, 32, 33, 34, 36, 40, 42, 43, 46, 47, 48, 49, 52, 53, 55, 60, 64, 66, 69, 77, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(2,7,9), 6, 4,9, true⟩, [41, 42, 73, 43, 50, 18], ⟨469, false, (289843/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [49, 67, 70, 29, 83, 24], ⟨57, true, (218121/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [50, 68, 71, 30, 79, 35, 76], ⟨267, true, (26829/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [51, 69, 72, 31, 23, 78, 43], ⟨279, true, (441839/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [52, 70, 73, 32, 39, 38, 64], ⟨179, true, (53851/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [53, 71, 74, 33, 36, 20, 13], ⟨679, true, (61047/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [6, 35, 19, 69, 45, 27, 83], ⟨237, true, (36479/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [7, 36, 20, 70, 26, 40], ⟨247, true, (32157/200000)⟩⟩]
def state35 : List Endpoint := [⟨247, true, (32157/200000)⟩, ⟨237, true, (36479/250000)⟩, ⟨679, true, (61047/250000)⟩, ⟨179, true, (53851/500000)⟩, ⟨279, true, (441839/1000000)⟩, ⟨267, true, (26829/250000)⟩, ⟨57, true, (218121/1000000)⟩, ⟨469, false, (289843/500000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 2,1, false⟩, [8, 37, 21, 71, 59, 25], ⟨127, false, (598539/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,9, false⟩, [9, 38, 22, 72, 59, 45, 12], ⟨279, false, (553603/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [10, 39, 23, 73, 82, 12], ⟨347, true, (34567/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, false⟩, [11, 40, 24, 74, 58, 79], ⟨137, false, (33953/62500)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 1,6, true⟩, [12, 41, 25, 75, 12], ⟨167, false, (74059/200000)⟩⟩, ⟨.polynomial 86, [94, 45, 15], ⟨34, true, (435379/1000000)⟩⟩, ⟨.polynomial 43, [95, 19, 82], ⟨13, true, (331099/1000000)⟩⟩, ⟨.polynomial 44, [96, 93, 29], ⟨38, true, (42031/125000)⟩⟩]
def state36 : List Endpoint := [⟨38, true, (42031/125000)⟩, ⟨13, true, (331099/1000000)⟩, ⟨34, true, (435379/1000000)⟩, ⟨167, false, (74059/200000)⟩, ⟨137, false, (33953/62500)⟩, ⟨347, true, (34567/250000)⟩, ⟨279, false, (553603/1000000)⟩, ⟨127, false, (598539/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 45, [96, 14, 82], ⟨45, true, (404121/1000000)⟩⟩, ⟨.polynomial 46, [94, 21, 85], ⟨123, true, (36159/125000)⟩⟩, ⟨.polynomial 47, [10, 44, 84], ⟨245, true, (98153/250000)⟩⟩, ⟨.polynomial 73, [11, 35, 82], ⟨124, true, (372319/500000)⟩⟩, ⟨.polynomial 87, [12, 16, 27], ⟨249, true, (697651/1000000)⟩⟩, ⟨.polynomial 1, [95, 94, 29], ⟨259, true, (122843/250000)⟩⟩, ⟨.polynomial 63, [26, 19, 51], ⟨127, true, (246517/500000)⟩⟩, ⟨.polynomial 88, [20, 96, 17], ⟨279, true, (55563/125000)⟩⟩]
def state37 : List Endpoint := [⟨279, true, (55563/125000)⟩, ⟨127, true, (246517/500000)⟩, ⟨259, true, (122843/250000)⟩, ⟨249, true, (697651/1000000)⟩, ⟨124, true, (372319/500000)⟩, ⟨245, true, (98153/250000)⟩, ⟨123, true, (36159/125000)⟩, ⟨45, true, (404121/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 89, [25, 97, 48], ⟨289, true, (108651/250000)⟩⟩, ⟨.polynomial 2, [14, 94, 91], ⟨345, true, (81067/250000)⟩⟩, ⟨.polynomial 48, [92, 39, 37], ⟨456, true, (79997/250000)⟩⟩, ⟨.polynomial 49, [90, 40, 56], ⟨146, true, (479589/1000000)⟩⟩, ⟨.polynomial 50, [41, 35, 22], ⟨469, true, (221679/500000)⟩⟩, ⟨.polynomial 4, [11, 66, 105, 9, 78], ⟨234, true, (65651/500000)⟩⟩, ⟨.polynomial 90, [10, 27, 22, 34, 21], ⟨246, true, (40313/250000)⟩⟩, ⟨.polynomial 52, [11, 104, 0, 67, 81], ⟨126, true, (20949/200000)⟩⟩]
def state38 : List Endpoint := [⟨126, true, (20949/200000)⟩, ⟨246, true, (40313/250000)⟩, ⟨234, true, (65651/500000)⟩, ⟨469, true, (221679/500000)⟩, ⟨146, true, (479589/1000000)⟩, ⟨456, true, (79997/250000)⟩, ⟨345, true, (81067/250000)⟩, ⟨289, true, (108651/250000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨126, true, (20949/200000)⟩, ⟨234, true, (65651/500000)⟩, ⟨469, true, (221679/500000)⟩, ⟨146, true, (479589/1000000)⟩, ⟨456, true, (79997/250000)⟩, ⟨345, true, (81067/250000)⟩, ⟨289, true, (108651/250000)⟩, ⟨279, true, (55563/125000)⟩, ⟨127, true, (246517/500000)⟩, ⟨259, true, (122843/250000)⟩, ⟨249, true, (697651/1000000)⟩, ⟨124, true, (372319/500000)⟩, ⟨245, true, (98153/250000)⟩, ⟨123, true, (36159/125000)⟩, ⟨45, true, (404121/1000000)⟩, ⟨38, true, (42031/125000)⟩, ⟨13, true, (331099/1000000)⟩, ⟨34, true, (435379/1000000)⟩, ⟨167, false, (74059/200000)⟩, ⟨137, false, (33953/62500)⟩, ⟨347, true, (34567/250000)⟩, ⟨279, false, (553603/1000000)⟩, ⟨127, false, (598539/1000000)⟩, ⟨237, true, (36479/250000)⟩, ⟨679, true, (61047/250000)⟩, ⟨179, true, (53851/500000)⟩, ⟨267, true, (26829/250000)⟩, ⟨57, true, (218121/1000000)⟩, ⟨469, false, (289843/500000)⟩, ⟨146, false, (283719/500000)⟩, ⟨16, true, (145099/1000000)⟩, ⟨579, true, (134317/1000000)⟩, ⟨378, true, (153921/1000000)⟩, ⟨278, true, (2267/12500)⟩, ⟨169, true, (25963/250000)⟩, ⟨467, true, (104143/1000000)⟩, ⟨239, true, (60489/200000)⟩, ⟨14, true, (280131/500000)⟩, ⟨157, true, (7791/50000)⟩, ⟨356, true, (214717/1000000)⟩, ⟨56, true, (7409/40000)⟩, ⟨149, true, (55659/500000)⟩, ⟨358, true, (26163/125000)⟩, ⟨347, false, (9771/40000)⟩, ⟨358, false, (2779603707/6875000000)⟩, ⟨349, false, (787056351047/1000000000000)⟩, ⟨345, false, (53784332439/125000000000)⟩, ⟨128, false, (19240418647/25000000000)⟩, ⟨249, false, (13032545921/15625000000)⟩, ⟨124, false, (862467927443/1000000000000)⟩, ⟨245, false, (67299825369/125000000000)⟩, ⟨15, false, (117124227357/200000000000)⟩, ⟨14, false, (138063/200000)⟩, ⟨13, false, (117124227357/200000000000)⟩, ⟨35, false, (848339/1000000)⟩, ⟨34, false, (158415918749/200000000000)⟩, ⟨28, false, (182051047257/343750000000)⟩, ⟨12, false, (36709156881/100000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (37819622361/137500000000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (71067390703/500000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (887009203/1562500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (142411632181/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (9453800377/15625000000)⟩, ⟨29, true, (81516268681/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 29, 30, 31, 32, 37, 38, 41, 42, 44, 45, 52, 54, 57, 59, 62, 66, 70, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.polynomial 91, [26, 6, 71, 33, 21], ⟨268, true, (57357/500000)⟩⟩, ⟨.polynomial 9, [17, 43, 16, 69, 55], ⟨138, true, (306697/1000000)⟩⟩, ⟨.polynomial 74, [70, 34, 69, 0, 21], ⟨358, true, (213349/1000000)⟩⟩, ⟨.polynomial 12, [20, 63, 80, 72, 46], ⟨48, true, (201163/1000000)⟩⟩, ⟨.polynomial 54, [5, 67, 16, 73, 50], ⟨248, true, (113239/1000000)⟩⟩, ⟨.polynomial 18, [87, 46, 81, 16, 57], ⟨129, true, (23063/200000)⟩⟩, ⟨.polynomial 19, [22, 64, 82, 74, 57], ⟨139, true, (35683/250000)⟩⟩, ⟨.polynomial 66, [44, 65, 83, 72, 58], ⟨149, true, (13943/125000)⟩⟩]
def state39 : List Endpoint := [⟨149, true, (13943/125000)⟩, ⟨139, true, (35683/250000)⟩, ⟨129, true, (23063/200000)⟩, ⟨248, true, (113239/1000000)⟩, ⟨48, true, (201163/1000000)⟩, ⟨358, true, (213349/1000000)⟩, ⟨138, true, (306697/1000000)⟩, ⟨268, true, (57357/500000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 75, [8, 43, 34, 11, 26], ⟨246, true, (168449/1000000)⟩⟩, ⟨.polynomial 76, [0, 43, 80, 12, 37], ⟨126, true, (107119/1000000)⟩⟩, ⟨.polynomial 67, [18, 45, 36, 71, 28], ⟨247, true, (33123/200000)⟩⟩, ⟨.polynomial 92, [0, 36, 18, 72, 33], ⟨479, true, (98867/1000000)⟩⟩, ⟨.polynomial 56, [17, 87, 75, 90, 81, 52, 56], ⟨46, true, (138587/1000000)⟩⟩, ⟨.polynomial 93, [81, 2, 51, 14, 80, 24, 63], ⟨137, true, (341249/1000000)⟩⟩, ⟨.polynomial 94, [80, 21, 48, 37, 7, 40, 36], ⟨369, true, (4799/40000)⟩⟩, ⟨.polynomial 58, [29, 86, 19, 95, 2, 24, 63], ⟨56, true, (189249/1000000)⟩⟩]
def state40 : List Endpoint := [⟨56, true, (189249/1000000)⟩, ⟨369, true, (4799/40000)⟩, ⟨137, true, (341249/1000000)⟩, ⟨46, true, (138587/1000000)⟩, ⟨479, true, (98867/1000000)⟩, ⟨247, true, (33123/200000)⟩, ⟨126, true, (107119/1000000)⟩, ⟨246, true, (168449/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 69, [81, 87, 19, 25, 20, 10, 64], ⟨156, true, (342621/1000000)⟩⟩, ⟨.polynomial 24, [54, 84, 78, 96, 94, 85, 63], ⟨17, true, (37457/100000)⟩⟩, ⟨.polynomial 25, [95, 15, 78, 97, 14, 85, 64], ⟨78, true, (220367/1000000)⟩⟩, ⟨.polynomial 26, [22, 86, 54, 87, 80, 58, 65], ⟨167, true, (287469/1000000)⟩⟩, ⟨.polynomial 26, [23, 87, 55, 88, 81, 59, 38], ⟨345, true, (334033/1000000)⟩⟩, ⟨.polynomial 77, [102, 13, 92, 58, 101, 24, 70], ⟨69, true, (163097/1000000)⟩⟩, ⟨.polynomial 95, [38, 82, 20, 99, 37, 83, 65], ⟨18, true, (92709/250000)⟩⟩, ⟨.polynomial 61, [24, 6, 93, 95, 36, 27, 72], ⟨356, true, (220909/1000000)⟩⟩]
def state41 : List Endpoint := [⟨356, true, (220909/1000000)⟩, ⟨18, true, (92709/250000)⟩, ⟨69, true, (163097/1000000)⟩, ⟨345, true, (334033/1000000)⟩, ⟨167, true, (287469/1000000)⟩, ⟨78, true, (220367/1000000)⟩, ⟨17, true, (37457/100000)⟩, ⟨156, true, (342621/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 29, [25, 55, 34, 91, 60, 88, 69], ⟨257, true, (7029/50000)⟩⟩, ⟨.polynomial 78, [94, 55, 21, 91, 40, 28, 80], ⟨168, true, (244247/1000000)⟩⟩, ⟨.polynomial 79, [38, 51, 88, 34, 35, 87, 74], ⟨157, true, (160457/1000000)⟩⟩, ⟨.polynomial 80, [96, 5, 23, 12, 42, 29, 82], ⟨689, true, (23783/100000)⟩⟩, ⟨.polynomial 81, [85, 65, 77], ⟨24, false, (334649/500000)⟩⟩, ⟨.polynomial 30, [110, 16, 20], ⟨24, true, (100009/250000)⟩⟩, ⟨.polynomial 82, [111, 105, 29], ⟨28, true, (150357/500000)⟩⟩, ⟨.polynomial 33, [108, 13, 92], ⟨14, true, (56057/100000)⟩⟩]
def state42 : List Endpoint := [⟨14, true, (56057/100000)⟩, ⟨28, true, (150357/500000)⟩, ⟨24, true, (100009/250000)⟩, ⟨24, false, (334649/500000)⟩, ⟨689, true, (23783/100000)⟩, ⟨157, true, (160457/1000000)⟩, ⟨168, true, (244247/1000000)⟩, ⟨257, true, (7029/50000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨14, true, (56057/100000)⟩, ⟨28, true, (150357/500000)⟩, ⟨24, true, (100009/250000)⟩, ⟨24, false, (334649/500000)⟩, ⟨689, true, (23783/100000)⟩, ⟨157, true, (160457/1000000)⟩, ⟨168, true, (244247/1000000)⟩, ⟨257, true, (7029/50000)⟩, ⟨356, true, (220909/1000000)⟩, ⟨18, true, (92709/250000)⟩, ⟨345, true, (334033/1000000)⟩, ⟨167, true, (287469/1000000)⟩, ⟨78, true, (220367/1000000)⟩, ⟨17, true, (37457/100000)⟩, ⟨56, true, (189249/1000000)⟩, ⟨369, true, (4799/40000)⟩, ⟨137, true, (341249/1000000)⟩, ⟨46, true, (138587/1000000)⟩, ⟨479, true, (98867/1000000)⟩, ⟨247, true, (33123/200000)⟩, ⟨126, true, (107119/1000000)⟩, ⟨246, true, (168449/1000000)⟩, ⟨149, true, (13943/125000)⟩, ⟨139, true, (35683/250000)⟩, ⟨129, true, (23063/200000)⟩, ⟨248, true, (113239/1000000)⟩, ⟨268, true, (57357/500000)⟩, ⟨234, true, (65651/500000)⟩, ⟨146, true, (479589/1000000)⟩, ⟨456, true, (79997/250000)⟩, ⟨279, true, (55563/125000)⟩, ⟨259, true, (122843/250000)⟩, ⟨45, true, (404121/1000000)⟩, ⟨38, true, (42031/125000)⟩, ⟨347, true, (34567/250000)⟩, ⟨279, false, (553603/1000000)⟩, ⟨127, false, (598539/1000000)⟩, ⟨679, true, (61047/250000)⟩, ⟨267, true, (26829/250000)⟩, ⟨57, true, (218121/1000000)⟩, ⟨146, false, (283719/500000)⟩, ⟨16, true, (145099/1000000)⟩, ⟨467, true, (104143/1000000)⟩, ⟨347, false, (9771/40000)⟩, ⟨358, false, (2779603707/6875000000)⟩, ⟨349, false, (787056351047/1000000000000)⟩, ⟨345, false, (53784332439/125000000000)⟩, ⟨128, false, (19240418647/25000000000)⟩, ⟨249, false, (13032545921/15625000000)⟩, ⟨124, false, (862467927443/1000000000000)⟩, ⟨245, false, (67299825369/125000000000)⟩, ⟨15, false, (117124227357/200000000000)⟩, ⟨14, false, (138063/200000)⟩, ⟨13, false, (117124227357/200000000000)⟩, ⟨35, false, (848339/1000000)⟩, ⟨34, false, (158415918749/200000000000)⟩, ⟨28, false, (182051047257/343750000000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (37819622361/137500000000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (887009203/1562500000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (9453800377/15625000000)⟩, ⟨29, true, (81516268681/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 31, 33, 35, 36, 39, 41, 46, 47, 52, 53, 54, 56, 58, 59, 61, 62, 67, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.polynomial 83, [71, 20, 64], ⟨123, true, (293119/1000000)⟩⟩, ⟨.polynomial 34, [72, 69, 16], ⟨239, true, (12239/40000)⟩⟩, ⟨.polynomial 70, [23, 22, 30], ⟨124, true, (755157/1000000)⟩⟩, ⟨.polynomial 71, [22, 33, 21], ⟨249, true, (354493/500000)⟩⟩, ⟨.polynomial 71, [23, 52, 34], ⟨479, false, (55991/250000)⟩⟩, ⟨.polynomial 37, [41, 43, 16], ⟨126, false, (101877/500000)⟩⟩, ⟨.polynomial 37, [26, 44, 17], ⟨127, true, (31369/62500)⟩⟩, ⟨.polynomial 84, [27, 33, 13], ⟨128, true, (2913/6250)⟩⟩]
def state43 : List Endpoint := [⟨128, true, (2913/6250)⟩, ⟨127, true, (31369/62500)⟩, ⟨126, false, (101877/500000)⟩, ⟨479, false, (55991/250000)⟩, ⟨249, true, (354493/500000)⟩, ⟨124, true, (755157/1000000)⟩, ⟨239, true, (12239/40000)⟩, ⟨123, true, (293119/1000000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 85, [34, 76, 12], ⟨289, true, (55693/125000)⟩⟩, ⟨.polynomial 96, [43, 25, 69], ⟨134, true, (572517/1000000)⟩⟩, ⟨.polynomial 39, [70, 52, 21], ⟨146, true, (121153/250000)⟩⟩, ⟨.polynomial 39, [51, 53, 22], ⟨147, false, (87913/500000)⟩⟩, ⟨.polynomial 72, [54, 30, 49], ⟨469, true, (223599/500000)⟩⟩, ⟨.polynomial 97, [42, 53], ⟨145, true, (4453/31250)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [17, 35, 31, 92, 47, 84, 81], ⟨368, true, (7711/50000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [71, 41, 87, 93, 89, 34, 74], ⟨467, true, (105751/1000000)⟩⟩]
def state44 : List Endpoint := [⟨467, true, (105751/1000000)⟩, ⟨368, true, (7711/50000)⟩, ⟨145, true, (4453/31250)⟩, ⟨469, true, (223599/500000)⟩, ⟨147, false, (87913/500000)⟩, ⟨146, true, (121153/250000)⟩, ⟨134, true, (572517/1000000)⟩, ⟨289, true, (55693/125000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [70, 24, 30, 91, 89, 39, 73], ⟨169, true, (52047/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,7, true⟩, [70, 81, 58, 92, 56, 82, 22], ⟨567, true, (61791/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,8, false⟩, [70, 78, 31, 92, 19, 43, 10], ⟨278, true, (18603/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [68, 8, 39, 40, 50, 80, 76], ⟨569, true, (316841/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [69, 80, 13, 39, 51, 81, 77], ⟨579, true, (33989/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [69, 8, 89, 42, 100, 21, 94], ⟨16, true, (145133/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [70, 9, 90, 43, 19, 46], ⟨126, true, (3359/31250)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,9, false⟩, [59, 34, 61, 0, 47, 58], ⟨269, false, (83891/500000)⟩⟩]
def state45 : List Endpoint := [⟨269, false, (83891/500000)⟩, ⟨126, true, (3359/31250)⟩, ⟨16, true, (145133/1000000)⟩, ⟨579, true, (33989/250000)⟩, ⟨569, true, (316841/1000000)⟩, ⟨278, true, (18603/100000)⟩, ⟨567, true, (61791/500000)⟩, ⟨169, true, (52047/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [60, 35, 62, 1, 51, 14, 58], ⟨346, true, (211661/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,8, false⟩, [60, 62, 93, 63, 6, 16], ⟨268, true, (5881/50000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 4,1, true⟩, [61, 63, 94, 64, 75, 14, 48], ⟨146, false, (558307/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 4,9, true⟩, [62, 64, 95, 65, 75, 22], ⟨469, false, (284951/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [74, 91, 93, 62, 99, 49, 97], ⟨267, true, (109307/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [75, 92, 94, 63, 27, 25, 60], ⟨279, true, (452659/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [76, 93, 95, 64, 53, 52, 87], ⟨179, true, (107757/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [77, 94, 96, 65, 46, 18, 11], ⟨679, true, (253963/1000000)⟩⟩]
def state46 : List Endpoint := [⟨679, true, (253963/1000000)⟩, ⟨179, true, (107757/1000000)⟩, ⟨279, true, (452659/1000000)⟩, ⟨267, true, (109307/1000000)⟩, ⟨469, false, (284951/500000)⟩, ⟨146, false, (558307/1000000)⟩, ⟨268, true, (5881/50000)⟩, ⟨346, true, (211661/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [5, 43, 16, 92, 59, 31, 103], ⟨237, true, (75313/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [6, 44, 17, 93, 30, 54], ⟨247, true, (21387/125000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, false⟩, [7, 45, 18, 94, 83, 28], ⟨127, false, (29469/50000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,9, false⟩, [8, 46, 19, 95, 83, 59, 11], ⟨279, false, (108653/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [9, 47, 20, 96, 26, 11], ⟨347, true, (1437/10000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 1,6, true⟩, [10, 48, 21, 97, 10], ⟨167, false, (89889/250000)⟩⟩, ⟨.polynomial 86, [113, 55, 13], ⟨34, true, (27703/62500)⟩⟩, ⟨.polynomial 43, [114, 17, 103], ⟨13, true, (331133/1000000)⟩⟩]
def state47 : List Endpoint := [⟨13, true, (331133/1000000)⟩, ⟨34, true, (27703/62500)⟩, ⟨167, false, (89889/250000)⟩, ⟨347, true, (1437/10000)⟩, ⟨279, false, (108653/200000)⟩, ⟨127, false, (29469/50000)⟩, ⟨247, true, (21387/125000)⟩, ⟨237, true, (75313/500000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨13, true, (331133/1000000)⟩, ⟨34, true, (27703/62500)⟩, ⟨167, false, (89889/250000)⟩, ⟨347, true, (1437/10000)⟩, ⟨279, false, (108653/200000)⟩, ⟨127, false, (29469/50000)⟩, ⟨247, true, (21387/125000)⟩, ⟨237, true, (75313/500000)⟩, ⟨679, true, (253963/1000000)⟩, ⟨179, true, (107757/1000000)⟩, ⟨279, true, (452659/1000000)⟩, ⟨267, true, (109307/1000000)⟩, ⟨469, false, (284951/500000)⟩, ⟨146, false, (558307/1000000)⟩, ⟨268, true, (5881/50000)⟩, ⟨346, true, (211661/1000000)⟩, ⟨126, true, (3359/31250)⟩, ⟨16, true, (145133/1000000)⟩, ⟨579, true, (33989/250000)⟩, ⟨569, true, (316841/1000000)⟩, ⟨278, true, (18603/100000)⟩, ⟨567, true, (61791/500000)⟩, ⟨169, true, (52047/500000)⟩, ⟨467, true, (105751/1000000)⟩, ⟨368, true, (7711/50000)⟩, ⟨145, true, (4453/31250)⟩, ⟨127, true, (31369/62500)⟩, ⟨239, true, (12239/40000)⟩, ⟨14, true, (56057/100000)⟩, ⟨24, true, (100009/250000)⟩, ⟨689, true, (23783/100000)⟩, ⟨157, true, (160457/1000000)⟩, ⟨257, true, (7029/50000)⟩, ⟨356, true, (220909/1000000)⟩, ⟨18, true, (92709/250000)⟩, ⟨345, true, (334033/1000000)⟩, ⟨167, true, (287469/1000000)⟩, ⟨78, true, (220367/1000000)⟩, ⟨56, true, (189249/1000000)⟩, ⟨137, true, (341249/1000000)⟩, ⟨479, true, (98867/1000000)⟩, ⟨149, true, (13943/125000)⟩, ⟨129, true, (23063/200000)⟩, ⟨248, true, (113239/1000000)⟩, ⟨45, true, (404121/1000000)⟩, ⟨57, true, (218121/1000000)⟩, ⟨347, false, (9771/40000)⟩, ⟨358, false, (2779603707/6875000000)⟩, ⟨349, false, (787056351047/1000000000000)⟩, ⟨345, false, (53784332439/125000000000)⟩, ⟨128, false, (19240418647/25000000000)⟩, ⟨249, false, (13032545921/15625000000)⟩, ⟨124, false, (862467927443/1000000000000)⟩, ⟨245, false, (67299825369/125000000000)⟩, ⟨15, false, (117124227357/200000000000)⟩, ⟨14, false, (138063/200000)⟩, ⟨13, false, (117124227357/200000000000)⟩, ⟨35, false, (848339/1000000)⟩, ⟨34, false, (158415918749/200000000000)⟩, ⟨28, false, (182051047257/343750000000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (37819622361/137500000000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (887009203/1562500000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (9453800377/15625000000)⟩, ⟨29, true, (81516268681/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 33, 38, 40, 42, 44, 45, 47, 48, 49, 50, 51, 52, 54, 56, 58, 62, 64, 65, 72, 79, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.polynomial 44, [78, 75, 24], ⟨38, true, (17011/50000)⟩⟩, ⟨.polynomial 46, [75, 17, 68], ⟨123, true, (18343/62500)⟩⟩, ⟨.polynomial 47, [8, 34, 68], ⟨245, true, (101169/250000)⟩⟩, ⟨.polynomial 73, [9, 29, 66], ⟨124, true, (383/500)⟩⟩, ⟨.polynomial 87, [10, 14, 44], ⟨249, true, (361311/500000)⟩⟩, ⟨.polynomial 1, [77, 76, 24], ⟨259, true, (502841/1000000)⟩⟩, ⟨.polynomial 63, [22, 17, 42], ⟨127, true, (63033/125000)⟩⟩, ⟨.polynomial 88, [18, 78, 15], ⟨279, true, (45627/100000)⟩⟩]
def state48 : List Endpoint := [⟨279, true, (45627/100000)⟩, ⟨127, true, (63033/125000)⟩, ⟨259, true, (502841/1000000)⟩, ⟨249, true, (361311/500000)⟩, ⟨124, true, (383/500)⟩, ⟨245, true, (101169/250000)⟩, ⟨123, true, (18343/62500)⟩, ⟨38, true, (17011/50000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 88, [12, 19, 79], ⟨679, false, (170479/500000)⟩⟩, ⟨.polynomial 89, [23, 80, 39], ⟨289, true, (8969/20000)⟩⟩, ⟨.polynomial 98, [13, 49, 73], ⟨134, true, (577949/1000000)⟩⟩, ⟨.polynomial 48, [77, 34, 32], ⟨456, true, (322333/1000000)⟩⟩, ⟨.polynomial 49, [75, 35, 48], ⟨146, true, (24311/50000)⟩⟩, ⟨.polynomial 4, [11, 56, 86, 9, 63], ⟨234, true, (27149/200000)⟩⟩, ⟨.polynomial 99, [7, 85, 56, 25, 18], ⟨126, true, (4381/40000)⟩⟩, ⟨.polynomial 91, [26, 5, 86, 35, 19], ⟨268, true, (4883/40000)⟩⟩]
def state49 : List Endpoint := [⟨268, true, (4883/40000)⟩, ⟨126, true, (4381/40000)⟩, ⟨234, true, (27149/200000)⟩, ⟨146, true, (24311/50000)⟩, ⟨456, true, (322333/1000000)⟩, ⟨134, true, (577949/1000000)⟩, ⟨289, true, (8969/20000)⟩, ⟨679, false, (170479/500000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 12, [17, 78, 93, 86, 62], ⟨48, true, (204159/1000000)⟩⟩, ⟨.polynomial 13, [3, 79, 23, 87, 63], ⟨248, true, (5841/50000)⟩⟩, ⟨.polynomial 100, [14, 83, 0, 43, 71], ⟨148, true, (5101/31250)⟩⟩, ⟨.polynomial 101, [8, 42, 34, 82, 32], ⟨347, true, (18091/125000)⟩⟩, ⟨.polynomial 18, [102, 61, 96, 16, 75], ⟨129, true, (118223/1000000)⟩⟩, ⟨.polynomial 19, [21, 81, 97, 90, 75], ⟨139, true, (142737/1000000)⟩⟩, ⟨.polynomial 66, [50, 82, 98, 47, 76], ⟨149, true, (2233/20000)⟩⟩, ⟨.polynomial 102, [57, 83, 99, 84, 77], ⟨189, true, (10257/100000)⟩⟩]
def state50 : List Endpoint := [⟨189, true, (10257/100000)⟩, ⟨149, true, (2233/20000)⟩, ⟨139, true, (142737/1000000)⟩, ⟨129, true, (118223/1000000)⟩, ⟨347, true, (18091/125000)⟩, ⟨148, true, (5101/31250)⟩, ⟨248, true, (5841/50000)⟩, ⟨48, true, (204159/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 75, [9, 47, 35, 11, 26], ⟨246, true, (90013/500000)⟩⟩, ⟨.polynomial 76, [0, 47, 96, 12, 37], ⟨126, true, (56113/500000)⟩⟩, ⟨.polynomial 67, [19, 49, 37, 89, 28], ⟨247, true, (22073/125000)⟩⟩, ⟨.polynomial 92, [0, 36, 19, 90, 32], ⟨479, true, (104281/1000000)⟩⟩, ⟨.polynomial 56, [63, 103, 93, 106, 98, 66, 75], ⟨46, true, (141759/1000000)⟩⟩, ⟨.polynomial 103, [3, 66, 40, 63, 22, 104, 31], ⟨28, true, (311947/1000000)⟩⟩, ⟨.polynomial 93, [99, 3, 61, 16, 98, 26, 83], ⟨137, true, (358959/1000000)⟩⟩, ⟨.polynomial 94, [98, 23, 53, 38, 9, 42, 36], ⟨369, true, (125071/1000000)⟩⟩]
def state51 : List Endpoint := [⟨369, true, (125071/1000000)⟩, ⟨137, true, (358959/1000000)⟩, ⟨28, true, (311947/1000000)⟩, ⟨46, true, (141759/1000000)⟩, ⟨479, true, (104281/1000000)⟩, ⟨247, true, (22073/125000)⟩, ⟨126, true, (56113/500000)⟩, ⟨246, true, (90013/500000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨369, true, (125071/1000000)⟩, ⟨137, true, (358959/1000000)⟩, ⟨28, true, (311947/1000000)⟩, ⟨46, true, (141759/1000000)⟩, ⟨479, true, (104281/1000000)⟩, ⟨247, true, (22073/125000)⟩, ⟨126, true, (56113/500000)⟩, ⟨246, true, (90013/500000)⟩, ⟨189, true, (10257/100000)⟩, ⟨149, true, (2233/20000)⟩, ⟨139, true, (142737/1000000)⟩, ⟨129, true, (118223/1000000)⟩, ⟨347, true, (18091/125000)⟩, ⟨148, true, (5101/31250)⟩, ⟨248, true, (5841/50000)⟩, ⟨48, true, (204159/1000000)⟩, ⟨268, true, (4883/40000)⟩, ⟨234, true, (27149/200000)⟩, ⟨146, true, (24311/50000)⟩, ⟨456, true, (322333/1000000)⟩, ⟨134, true, (577949/1000000)⟩, ⟨679, false, (170479/500000)⟩, ⟨279, true, (45627/100000)⟩, ⟨127, true, (63033/125000)⟩, ⟨259, true, (502841/1000000)⟩, ⟨249, true, (361311/500000)⟩, ⟨245, true, (101169/250000)⟩, ⟨123, true, (18343/62500)⟩, ⟨38, true, (17011/50000)⟩, ⟨167, false, (89889/250000)⟩, ⟨279, false, (108653/200000)⟩, ⟨127, false, (29469/50000)⟩, ⟨679, true, (253963/1000000)⟩, ⟨179, true, (107757/1000000)⟩, ⟨267, true, (109307/1000000)⟩, ⟨146, false, (558307/1000000)⟩, ⟨16, true, (145133/1000000)⟩, ⟨579, true, (33989/250000)⟩, ⟨567, true, (61791/500000)⟩, ⟨169, true, (52047/500000)⟩, ⟨467, true, (105751/1000000)⟩, ⟨239, true, (12239/40000)⟩, ⟨14, true, (56057/100000)⟩, ⟨24, true, (100009/250000)⟩, ⟨257, true, (7029/50000)⟩, ⟨356, true, (220909/1000000)⟩, ⟨45, true, (404121/1000000)⟩, ⟨57, true, (218121/1000000)⟩, ⟨347, false, (9771/40000)⟩, ⟨358, false, (2779603707/6875000000)⟩, ⟨349, false, (787056351047/1000000000000)⟩, ⟨345, false, (53784332439/125000000000)⟩, ⟨128, false, (19240418647/25000000000)⟩, ⟨249, false, (13032545921/15625000000)⟩, ⟨124, false, (862467927443/1000000000000)⟩, ⟨245, false, (67299825369/125000000000)⟩, ⟨15, false, (117124227357/200000000000)⟩, ⟨14, false, (138063/200000)⟩, ⟨13, false, (117124227357/200000000000)⟩, ⟨35, false, (848339/1000000)⟩, ⟨34, false, (158415918749/200000000000)⟩, ⟨28, false, (182051047257/343750000000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (887009203/1562500000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (9453800377/15625000000)⟩, ⟨29, true, (81516268681/500000000000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 23, 24, 25, 26, 27, 29, 30, 31, 34, 36, 37, 40, 41, 43, 45, 49, 50, 53, 54, 55, 59, 60, 61, 64, 65, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.polynomial 104, [62, 5, 9, 44, 65, 23, 30], ⟨145, true, (145443/1000000)⟩⟩, ⟨.polynomial 58, [47, 73, 20, 82, 4, 25, 54], ⟨56, true, (7741/40000)⟩⟩, ⟨.polynomial 69, [1, 74, 20, 26, 21, 13, 55], ⟨156, true, (35503/100000)⟩⟩, ⟨.polynomial 24, [45, 72, 67, 83, 81, 73, 54], ⟨17, true, (374637/1000000)⟩⟩, ⟨.polynomial 26, [22, 73, 44, 74, 68, 49, 55], ⟨167, true, (146181/500000)⟩⟩, ⟨.polynomial 26, [23, 74, 45, 75, 69, 50, 34], ⟨345, true, (69973/200000)⟩⟩, ⟨.polynomial 61, [23, 3, 26, 79, 33, 25, 60], ⟨356, true, (45577/200000)⟩⟩, ⟨.polynomial 29, [24, 44, 32, 76, 48, 74, 57], ⟨257, true, (144989/1000000)⟩⟩]
def state52 : List Endpoint := [⟨257, true, (144989/1000000)⟩, ⟨356, true, (45577/200000)⟩, ⟨345, true, (69973/200000)⟩, ⟨167, true, (146181/500000)⟩, ⟨17, true, (374637/1000000)⟩, ⟨156, true, (35503/100000)⟩, ⟨56, true, (7741/40000)⟩, ⟨145, true, (145443/1000000)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 78, [79, 44, 23, 76, 36, 26, 68], ⟨168, true, (3904/15625)⟩⟩, ⟨.polynomial 105, [35, 48, 74, 15, 33, 27, 62], ⟨156, true, (178071/500000)⟩⟩, ⟨.polynomial 79, [36, 43, 75, 33, 34, 74, 63], ⟨157, true, (41143/250000)⟩⟩, ⟨.polynomial 106, [73, 51, 20, 49, 76, 6, 32], ⟨145, true, (149057/1000000)⟩⟩, ⟨.polynomial 81, [55, 54, 66], ⟨12, true, (49069/500000)⟩⟩, ⟨.polynomial 33, [91, 9, 77], ⟨14, true, (560637/1000000)⟩⟩, ⟨.polynomial 83, [89, 20, 82], ⟨123, true, (149113/500000)⟩⟩, ⟨.polynomial 34, [90, 87, 15], ⟨239, true, (311071/1000000)⟩⟩]
def state53 : List Endpoint := [⟨239, true, (311071/1000000)⟩, ⟨123, true, (149113/500000)⟩, ⟨14, true, (560637/1000000)⟩, ⟨12, true, (49069/500000)⟩, ⟨145, true, (149057/1000000)⟩, ⟨157, true, (41143/250000)⟩, ⟨156, true, (178071/500000)⟩, ⟨168, true, (3904/15625)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 70, [23, 22, 34], ⟨124, true, (97309/125000)⟩⟩, ⟨.polynomial 71, [22, 39, 21], ⟨249, true, (147427/200000)⟩⟩, ⟨.polynomial 37, [49, 52, 13], ⟨126, false, (187711/1000000)⟩⟩, ⟨.polynomial 37, [25, 53, 14], ⟨127, true, (102779/200000)⟩⟩, ⟨.polynomial 84, [26, 36, 11], ⟨128, true, (484157/1000000)⟩⟩, ⟨.polynomial 96, [33, 22, 85], ⟨134, true, (596687/1000000)⟩⟩, ⟨.polynomial 39, [86, 62, 17], ⟨146, true, (491113/1000000)⟩⟩, ⟨.polynomial 39, [58, 63, 18], ⟨147, false, (80097/500000)⟩⟩]
def state54 : List Endpoint := [⟨147, false, (80097/500000)⟩, ⟨146, true, (491113/1000000)⟩, ⟨134, true, (596687/1000000)⟩, ⟨128, true, (484157/1000000)⟩, ⟨127, true, (102779/200000)⟩, ⟨126, false, (187711/1000000)⟩, ⟨249, true, (147427/200000)⟩, ⟨124, true, (97309/125000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 72, [64, 28, 56], ⟨469, true, (92799/200000)⟩⟩, ⟨.polynomial 41, [19], ⟨135, false, (130027/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [87, 42, 102, 108, 104, 31, 89], ⟨467, true, (107677/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [86, 20, 25, 106, 104, 37, 89], ⟨169, true, (52173/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,7, true⟩, [86, 96, 64, 107, 75, 97, 17], ⟨567, true, (24847/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,8, false⟩, [86, 93, 25, 107, 31, 43, 8], ⟨278, true, (38519/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [84, 7, 36, 37, 54, 95, 92], ⟨569, true, (163187/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [85, 95, 11, 36, 55, 96, 93], ⟨579, true, (137193/1000000)⟩⟩]
def state55 : List Endpoint := [⟨579, true, (137193/1000000)⟩, ⟨569, true, (163187/500000)⟩, ⟨278, true, (38519/200000)⟩, ⟨567, true, (24847/200000)⟩, ⟨169, true, (52173/500000)⟩, ⟨467, true, (107677/1000000)⟩, ⟨135, false, (130027/200000)⟩, ⟨469, true, (92799/200000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨579, true, (137193/1000000)⟩, ⟨569, true, (163187/500000)⟩, ⟨278, true, (38519/200000)⟩, ⟨567, true, (24847/200000)⟩, ⟨169, true, (52173/500000)⟩, ⟨467, true, (107677/1000000)⟩, ⟨135, false, (130027/200000)⟩, ⟨469, true, (92799/200000)⟩, ⟨147, false, (80097/500000)⟩, ⟨134, true, (596687/1000000)⟩, ⟨128, true, (484157/1000000)⟩, ⟨127, true, (102779/200000)⟩, ⟨126, false, (187711/1000000)⟩, ⟨249, true, (147427/200000)⟩, ⟨124, true, (97309/125000)⟩, ⟨239, true, (311071/1000000)⟩, ⟨123, true, (149113/500000)⟩, ⟨14, true, (560637/1000000)⟩, ⟨12, true, (49069/500000)⟩, ⟨145, true, (149057/1000000)⟩, ⟨157, true, (41143/250000)⟩, ⟨156, true, (178071/500000)⟩, ⟨168, true, (3904/15625)⟩, ⟨257, true, (144989/1000000)⟩, ⟨345, true, (69973/200000)⟩, ⟨167, true, (146181/500000)⟩, ⟨56, true, (7741/40000)⟩, ⟨369, true, (125071/1000000)⟩, ⟨137, true, (358959/1000000)⟩, ⟨46, true, (141759/1000000)⟩, ⟨479, true, (104281/1000000)⟩, ⟨246, true, (90013/500000)⟩, ⟨189, true, (10257/100000)⟩, ⟨149, true, (2233/20000)⟩, ⟨139, true, (142737/1000000)⟩, ⟨129, true, (118223/1000000)⟩, ⟨347, true, (18091/125000)⟩, ⟨148, true, (5101/31250)⟩, ⟨248, true, (5841/50000)⟩, ⟨234, true, (27149/200000)⟩, ⟨259, true, (502841/1000000)⟩, ⟨279, false, (108653/200000)⟩, ⟨127, false, (29469/50000)⟩, ⟨679, true, (253963/1000000)⟩, ⟨267, true, (109307/1000000)⟩, ⟨347, false, (9771/40000)⟩, ⟨358, false, (2779603707/6875000000)⟩, ⟨349, false, (787056351047/1000000000000)⟩, ⟨345, false, (53784332439/125000000000)⟩, ⟨128, false, (19240418647/25000000000)⟩, ⟨249, false, (13032545921/15625000000)⟩, ⟨124, false, (862467927443/1000000000000)⟩, ⟨245, false, (67299825369/125000000000)⟩, ⟨15, false, (117124227357/200000000000)⟩, ⟨14, false, (138063/200000)⟩, ⟨34, false, (158415918749/200000000000)⟩, ⟨28, false, (182051047257/343750000000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (887009203/1562500000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 30, 32, 33, 35, 36, 39, 40, 41, 42, 43, 44, 45, 46, 49, 56, 62, 63, 64, 66, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 114] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [50, 7, 67, 31, 18, 17, 72], ⟨16, true, (147999/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [51, 8, 68, 32, 15, 36], ⟨126, true, (28079/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 1,8, false⟩, [52, 9, 69, 33, 51, 39, 34], ⟨168, false, (95471/200000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,8, false⟩, [45, 28, 47, 1, 13, 5], ⟨268, true, (63247/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,9, false⟩, [46, 29, 48, 2, 39, 45], ⟨269, false, (151099/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [47, 30, 49, 3, 44, 14, 41], ⟨346, true, (222943/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 4,1, true⟩, [47, 49, 73, 50, 57, 14, 39], ⟨146, false, (136563/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [55, 69, 71, 43, 77, 38, 75], ⟨267, true, (111809/1000000)⟩⟩]
def state56 : List Endpoint := [⟨267, true, (111809/1000000)⟩, ⟨146, false, (136563/250000)⟩, ⟨346, true, (222943/1000000)⟩, ⟨269, false, (151099/1000000)⟩, ⟨268, true, (63247/500000)⟩, ⟨168, false, (95471/200000)⟩, ⟨126, true, (28079/250000)⟩, ⟨16, true, (147999/1000000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [56, 70, 72, 44, 23, 21, 48], ⟨279, true, (93533/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [57, 71, 73, 45, 43, 42, 66], ⟨179, true, (107781/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [58, 72, 74, 46, 37, 17, 11], ⟨679, true, (266037/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [4, 36, 16, 70, 50, 27, 81], ⟨237, true, (156331/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [5, 37, 17, 71, 26, 43], ⟨247, true, (184101/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, false⟩, [6, 38, 18, 72, 64, 25], ⟨127, false, (577581/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,9, false⟩, [7, 39, 19, 73, 64, 49, 9], ⟨279, false, (265043/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [8, 40, 20, 74, 24, 9], ⟨347, true, (6223/40000)⟩⟩]
def state57 : List Endpoint := [⟨347, true, (6223/40000)⟩, ⟨279, false, (265043/500000)⟩, ⟨127, false, (577581/1000000)⟩, ⟨247, true, (184101/1000000)⟩, ⟨237, true, (156331/1000000)⟩, ⟨679, true, (266037/1000000)⟩, ⟨179, true, (107781/1000000)⟩, ⟨279, true, (93533/200000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 1,6, true⟩, [9, 41, 21, 75, 9], ⟨167, false, (13823/40000)⟩⟩, ⟨.polynomial 43, [91, 16, 80], ⟨13, true, (333999/1000000)⟩⟩, ⟨.polynomial 46, [88, 16, 81], ⟨123, true, (74579/250000)⟩⟩, ⟨.polynomial 47, [6, 42, 81], ⟨245, true, (42209/100000)⟩⟩, ⟨.polynomial 73, [7, 31, 79], ⟨124, true, (197749/250000)⟩⟩, ⟨.polynomial 87, [8, 12, 51], ⟨249, true, (756047/1000000)⟩⟩, ⟨.polynomial 1, [90, 89, 23], ⟨259, true, (256187/500000)⟩⟩, ⟨.polynomial 63, [21, 15, 48], ⟨127, true, (516487/1000000)⟩⟩]
def state58 : List Endpoint := [⟨127, true, (516487/1000000)⟩, ⟨259, true, (256187/500000)⟩, ⟨249, true, (756047/1000000)⟩, ⟨124, true, (197749/250000)⟩, ⟨245, true, (42209/100000)⟩, ⟨123, true, (74579/250000)⟩, ⟨13, true, (333999/1000000)⟩, ⟨167, false, (13823/40000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 107, [22, 20, 46], ⟨128, true, (244333/500000)⟩⟩, ⟨.polynomial 88, [17, 92, 14], ⟨279, true, (235423/500000)⟩⟩, ⟨.polynomial 88, [11, 18, 93], ⟨679, false, (325277/1000000)⟩⟩, ⟨.polynomial 98, [11, 55, 86], ⟨134, true, (303767/500000)⟩⟩, ⟨.polynomial 49, [87, 33, 53], ⟨146, true, (493039/1000000)⟩⟩, ⟨.polynomial 4, [10, 67, 98, 8, 78], ⟨234, true, (2201/15625)⟩⟩, ⟨.polynomial 108, [18, 97, 45, 22, 15], ⟨236, true, (1163/12500)⟩⟩, ⟨.polynomial 90, [10, 23, 18, 29, 17], ⟨246, true, (94461/500000)⟩⟩]
def state59 : List Endpoint := [⟨246, true, (94461/500000)⟩, ⟨236, true, (1163/12500)⟩, ⟨234, true, (2201/15625)⟩, ⟨146, true, (493039/1000000)⟩, ⟨134, true, (303767/500000)⟩, ⟨679, false, (325277/1000000)⟩, ⟨279, true, (235423/500000)⟩, ⟨128, true, (244333/500000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨246, true, (94461/500000)⟩, ⟨236, true, (1163/12500)⟩, ⟨234, true, (2201/15625)⟩, ⟨146, true, (493039/1000000)⟩, ⟨134, true, (303767/500000)⟩, ⟨679, false, (325277/1000000)⟩, ⟨279, true, (235423/500000)⟩, ⟨128, true, (244333/500000)⟩, ⟨127, true, (516487/1000000)⟩, ⟨259, true, (256187/500000)⟩, ⟨249, true, (756047/1000000)⟩, ⟨124, true, (197749/250000)⟩, ⟨245, true, (42209/100000)⟩, ⟨13, true, (333999/1000000)⟩, ⟨167, false, (13823/40000)⟩, ⟨279, false, (265043/500000)⟩, ⟨127, false, (577581/1000000)⟩, ⟨247, true, (184101/1000000)⟩, ⟨237, true, (156331/1000000)⟩, ⟨679, true, (266037/1000000)⟩, ⟨179, true, (107781/1000000)⟩, ⟨267, true, (111809/1000000)⟩, ⟨146, false, (136563/250000)⟩, ⟨346, true, (222943/1000000)⟩, ⟨168, false, (95471/200000)⟩, ⟨579, true, (137193/1000000)⟩, ⟨278, true, (38519/200000)⟩, ⟨567, true, (24847/200000)⟩, ⟨169, true, (52173/500000)⟩, ⟨467, true, (107677/1000000)⟩, ⟨135, false, (130027/200000)⟩, ⟨239, true, (311071/1000000)⟩, ⟨14, true, (560637/1000000)⟩, ⟨12, true, (49069/500000)⟩, ⟨145, true, (149057/1000000)⟩, ⟨157, true, (41143/250000)⟩, ⟨156, true, (178071/500000)⟩, ⟨345, true, (69973/200000)⟩, ⟨167, true, (146181/500000)⟩, ⟨56, true, (7741/40000)⟩, ⟨46, true, (141759/1000000)⟩, ⟨149, true, (2233/20000)⟩, ⟨129, true, (118223/1000000)⟩, ⟨347, false, (9771/40000)⟩, ⟨358, false, (2779603707/6875000000)⟩, ⟨349, false, (787056351047/1000000000000)⟩, ⟨345, false, (53784332439/125000000000)⟩, ⟨128, false, (19240418647/25000000000)⟩, ⟨249, false, (13032545921/15625000000)⟩, ⟨124, false, (862467927443/1000000000000)⟩, ⟨245, false, (67299825369/125000000000)⟩, ⟨15, false, (117124227357/200000000000)⟩, ⟨14, false, (138063/200000)⟩, ⟨34, false, (158415918749/200000000000)⟩, ⟨28, false, (182051047257/343750000000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (887009203/1562500000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 17, 18, 19, 20, 21, 22, 24, 25, 26, 29, 32, 34, 35, 36, 37, 38, 47, 49, 50, 51, 52, 53, 56, 57, 58, 61, 65, 67, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.polynomial 52, [11, 65, 0, 42, 48], ⟨126, true, (114973/1000000)⟩⟩, ⟨.polynomial 109, [0, 27, 8, 22, 17], ⟨268, true, (66467/500000)⟩⟩, ⟨.polynomial 99, [10, 67, 44, 23, 17], ⟨126, true, (2311/20000)⟩⟩, ⟨.polynomial 13, [5, 59, 20, 67, 46], ⟨248, true, (3093/25000)⟩⟩, ⟨.polynomial 101, [8, 33, 27, 61, 26], ⟨347, true, (157713/1000000)⟩⟩, ⟨.polynomial 18, [38, 46, 74, 16, 57], ⟨129, true, (30609/250000)⟩⟩, ⟨.polynomial 19, [19, 61, 75, 69, 57], ⟨139, true, (17899/125000)⟩⟩, ⟨.polynomial 55, [11, 62, 0, 41, 37], ⟨149, true, (23947/200000)⟩⟩]
def state60 : List Endpoint := [⟨149, true, (23947/200000)⟩, ⟨139, true, (17899/125000)⟩, ⟨129, true, (30609/250000)⟩, ⟨347, true, (157713/1000000)⟩, ⟨248, true, (3093/25000)⟩, ⟨126, true, (2311/20000)⟩, ⟨268, true, (66467/500000)⟩, ⟨126, true, (114973/1000000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 75, [5, 37, 29, 11, 22], ⟨246, true, (48881/250000)⟩⟩, ⟨.polynomial 110, [30, 37, 74, 47, 14], ⟨126, true, (3733/31250)⟩⟩, ⟨.polynomial 67, [18, 39, 31, 67, 24], ⟨247, true, (9551/50000)⟩⟩, ⟨.polynomial 92, [0, 31, 17, 68, 27], ⟨479, true, (111459/1000000)⟩⟩, ⟨.polynomial 111, [33, 0, 18, 41, 17], ⟨247, true, (194177/1000000)⟩⟩, ⟨.polynomial 112, [3, 83, 34, 45, 21, 53, 27], ⟨24, true, (425407/1000000)⟩⟩, ⟨.polynomial 56, [51, 82, 73, 85, 78, 53, 58], ⟨46, true, (9149/62500)⟩⟩, ⟨.polynomial 113, [78, 6, 51, 17, 76, 27, 64], ⟨356, true, (232377/1000000)⟩⟩]
def state61 : List Endpoint := [⟨356, true, (232377/1000000)⟩, ⟨46, true, (9149/62500)⟩, ⟨24, true, (425407/1000000)⟩, ⟨247, true, (194177/1000000)⟩, ⟨479, true, (111459/1000000)⟩, ⟨247, true, (9551/50000)⟩, ⟨126, true, (3733/31250)⟩, ⟨246, true, (48881/250000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 93, [79, 3, 51, 18, 78, 27, 66], ⟨137, true, (384429/1000000)⟩⟩, ⟨.polynomial 94, [78, 23, 45, 35, 10, 38, 33], ⟨369, true, (2059/15625)⟩⟩, ⟨.polynomial 26, [21, 80, 47, 81, 75, 2, 64], ⟨167, true, (37357/125000)⟩⟩, ⟨.polynomial 26, [22, 81, 48, 82, 76, 3, 33], ⟨345, true, (74421/200000)⟩⟩, ⟨.polynomial 29, [22, 45, 30, 82, 51, 80, 65], ⟨257, true, (75323/500000)⟩⟩, ⟨.polynomial 114, [24, 30, 11, 79, 12, 76, 70], ⟨569, true, (81717/250000)⟩⟩, ⟨.polynomial 115, [86, 12, 18, 83, 89, 25, 46], ⟨234, true, (17929/125000)⟩⟩, ⟨.polynomial 105, [35, 51, 81, 13, 32, 26, 71], ⟨156, true, (73799/200000)⟩⟩]
def state62 : List Endpoint := [⟨156, true, (73799/200000)⟩, ⟨234, true, (17929/125000)⟩, ⟨569, true, (81717/250000)⟩, ⟨257, true, (75323/500000)⟩, ⟨345, true, (74421/200000)⟩, ⟨167, true, (37357/125000)⟩, ⟨369, true, (2059/15625)⟩, ⟨137, true, (384429/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨156, true, (73799/200000)⟩, ⟨234, true, (17929/125000)⟩, ⟨569, true, (81717/250000)⟩, ⟨257, true, (75323/500000)⟩, ⟨345, true, (74421/200000)⟩, ⟨167, true, (37357/125000)⟩, ⟨369, true, (2059/15625)⟩, ⟨137, true, (384429/1000000)⟩, ⟨46, true, (9149/62500)⟩, ⟨24, true, (425407/1000000)⟩, ⟨247, true, (194177/1000000)⟩, ⟨479, true, (111459/1000000)⟩, ⟨126, true, (3733/31250)⟩, ⟨246, true, (48881/250000)⟩, ⟨149, true, (23947/200000)⟩, ⟨139, true, (17899/125000)⟩, ⟨129, true, (30609/250000)⟩, ⟨347, true, (157713/1000000)⟩, ⟨248, true, (3093/25000)⟩, ⟨268, true, (66467/500000)⟩, ⟨236, true, (1163/12500)⟩, ⟨146, true, (493039/1000000)⟩, ⟨679, false, (325277/1000000)⟩, ⟨279, true, (235423/500000)⟩, ⟨259, true, (256187/500000)⟩, ⟨679, true, (266037/1000000)⟩, ⟨267, true, (111809/1000000)⟩, ⟨346, true, (222943/1000000)⟩, ⟨567, true, (24847/200000)⟩, ⟨467, true, (107677/1000000)⟩, ⟨14, true, (560637/1000000)⟩, ⟨349, false, (787056351047/1000000000000)⟩, ⟨345, false, (53784332439/125000000000)⟩, ⟨128, false, (19240418647/25000000000)⟩, ⟨249, false, (13032545921/15625000000)⟩, ⟨124, false, (862467927443/1000000000000)⟩, ⟨245, false, (67299825369/125000000000)⟩, ⟨14, false, (138063/200000)⟩, ⟨34, false, (158415918749/200000000000)⟩, ⟨28, false, (182051047257/343750000000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (887009203/1562500000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 22, 25, 27, 29, 30, 33, 43, 45, 47, 51, 53, 56, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.polynomial 106, [40, 29, 14, 28, 43, 5, 22], ⟨145, true, (161963/1000000)⟩⟩, ⟨.polynomial 81, [10, 31, 36], ⟨12, true, (15447/125000)⟩⟩, ⟨.polynomial 83, [22, 14, 47], ⟨123, true, (38187/125000)⟩⟩, ⟨.polynomial 34, [23, 51, 9], ⟨239, true, (39727/125000)⟩⟩, ⟨.polynomial 35, [14, 7, 48], ⟨245, true, (437823/1000000)⟩⟩, ⟨.polynomial 116, [0, 39, 29], ⟨459, true, (58057/500000)⟩⟩, ⟨.polynomial 70, [19, 18, 27], ⟨124, true, (808019/1000000)⟩⟩, ⟨.polynomial 117, [42, 17, 49], ⟨127, false, (575291/1000000)⟩⟩]
def state63 : List Endpoint := [⟨127, false, (575291/1000000)⟩, ⟨124, true, (808019/1000000)⟩, ⟨459, true, (58057/500000)⟩, ⟨245, true, (437823/1000000)⟩, ⟨239, true, (39727/125000)⟩, ⟨123, true, (38187/125000)⟩, ⟨12, true, (15447/125000)⟩, ⟨145, true, (161963/1000000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 71, [18, 42, 19], ⟨279, false, (528447/1000000)⟩⟩, ⟨.polynomial 71, [19, 32, 20], ⟨249, true, (388241/500000)⟩⟩, ⟨.polynomial 118, [59, 22, 10], ⟨125, true, (581451/1000000)⟩⟩, ⟨.polynomial 36, [60, 59, 13], ⟨259, true, (128217/250000)⟩⟩, ⟨.polynomial 37, [4, 38, 17], ⟨126, false, (82313/500000)⟩⟩, ⟨.polynomial 37, [25, 39, 18], ⟨127, true, (530121/1000000)⟩⟩, ⟨.polynomial 96, [31, 21, 56], ⟨134, true, (317571/500000)⟩⟩, ⟨.polynomial 39, [57, 44, 20], ⟨146, true, (499533/1000000)⟩⟩]
def state64 : List Endpoint := [⟨146, true, (499533/1000000)⟩, ⟨134, true, (317571/500000)⟩, ⟨127, true, (530121/1000000)⟩, ⟨126, false, (82313/500000)⟩, ⟨259, true, (128217/250000)⟩, ⟨125, true, (581451/1000000)⟩, ⟨249, true, (388241/500000)⟩, ⟨279, false, (528447/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 72, [45, 27, 41], ⟨469, true, (485173/1000000)⟩⟩, ⟨.polynomial 119, [16], ⟨134, false, (838037/1000000)⟩⟩, ⟨.polynomial 41, [22], ⟨135, false, (125579/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [58, 38, 70, 74, 72, 29, 60], ⟨467, true, (110767/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [58, 47, 28, 74, 72, 35, 34], ⟨169, true, (52707/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 3,4, false⟩, [57, 65, 24, 31, 22, 25], ⟨347, true, (158977/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [57, 6, 34, 35, 10, 16, 62], ⟨569, true, (42423/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,3, false⟩, [58, 65, 9, 33, 24, 20], ⟨237, true, (156941/1000000)⟩⟩]
def state65 : List Endpoint := [⟨237, true, (156941/1000000)⟩, ⟨569, true, (42423/125000)⟩, ⟨347, true, (158977/1000000)⟩, ⟨169, true, (52707/500000)⟩, ⟨467, true, (110767/1000000)⟩, ⟨135, false, (125579/200000)⟩, ⟨134, false, (838037/1000000)⟩, ⟨469, true, (485173/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 4,1, true⟩, [59, 66, 10, 34, 59], ⟨147, false, (13817/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [60, 67, 11, 35, 13, 19, 65], ⟨579, true, (152481/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,9, false⟩, [18, 31, 52, 38, 42, 17], ⟨269, false, (63713/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [19, 32, 53, 39, 28, 12, 5], ⟨346, true, (15139/62500)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,3, false⟩, [19, 53, 76, 54, 4, 24], ⟨236, true, (94863/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,4, false⟩, [20, 54, 77, 55, 39, 19], ⟨246, true, (198461/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 4,1, true⟩, [21, 55, 78, 56, 65, 5, 44], ⟨146, false, (263593/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [63, 75, 77, 9, 2, 1, 80], ⟨267, true, (116197/1000000)⟩⟩]
def state66 : List Endpoint := [⟨267, true, (116197/1000000)⟩, ⟨146, false, (263593/500000)⟩, ⟨246, true, (198461/1000000)⟩, ⟨236, true, (94863/1000000)⟩, ⟨346, true, (15139/62500)⟩, ⟨269, false, (63713/500000)⟩, ⟨579, true, (152481/1000000)⟩, ⟨147, false, (13817/100000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def kept67 : List Endpoint := [⟨267, true, (116197/1000000)⟩, ⟨146, false, (263593/500000)⟩, ⟨246, true, (198461/1000000)⟩, ⟨236, true, (94863/1000000)⟩, ⟨346, true, (15139/62500)⟩, ⟨269, false, (63713/500000)⟩, ⟨579, true, (152481/1000000)⟩, ⟨569, true, (42423/125000)⟩, ⟨347, true, (158977/1000000)⟩, ⟨169, true, (52707/500000)⟩, ⟨467, true, (110767/1000000)⟩, ⟨135, false, (125579/200000)⟩, ⟨134, false, (838037/1000000)⟩, ⟨469, true, (485173/1000000)⟩, ⟨134, true, (317571/500000)⟩, ⟨127, true, (530121/1000000)⟩, ⟨126, false, (82313/500000)⟩, ⟨259, true, (128217/250000)⟩, ⟨125, true, (581451/1000000)⟩, ⟨249, true, (388241/500000)⟩, ⟨124, true, (808019/1000000)⟩, ⟨239, true, (39727/125000)⟩, ⟨12, true, (15447/125000)⟩, ⟨167, true, (37357/125000)⟩, ⟨369, true, (2059/15625)⟩, ⟨137, true, (384429/1000000)⟩, ⟨479, true, (111459/1000000)⟩, ⟨126, true, (3733/31250)⟩, ⟨149, true, (23947/200000)⟩, ⟨139, true, (17899/125000)⟩, ⟨129, true, (30609/250000)⟩, ⟨248, true, (3093/25000)⟩, ⟨349, false, (787056351047/1000000000000)⟩, ⟨345, false, (53784332439/125000000000)⟩, ⟨128, false, (19240418647/25000000000)⟩, ⟨249, false, (13032545921/15625000000)⟩, ⟨124, false, (862467927443/1000000000000)⟩, ⟨245, false, (67299825369/125000000000)⟩, ⟨14, false, (138063/200000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (887009203/1562500000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩]
theorem retainChecked67 : references state66 [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 25, 28, 30, 37, 38, 39, 43, 44, 46, 47, 48, 50, 63, 64, 65, 66, 67, 68, 69, 72, 74, 76, 77, 78, 79, 80, 81, 82, 84] = some kept67 := by decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [33, 41, 43, 8, 21, 19, 17], ⟨279, true, (489019/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [34, 42, 44, 9, 30, 29, 40], ⟨179, true, (109627/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [35, 43, 45, 10, 26, 15, 9], ⟨679, true, (142433/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [4, 26, 13, 43, 23, 5], ⟨247, true, (102391/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,5, false⟩, [5, 27, 14, 44, 41, 22, 50], ⟨257, false, (47931/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, false⟩, [6, 28, 15, 45, 41, 21], ⟨127, false, (11163/20000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,9, false⟩, [7, 29, 16, 46, 41, 36, 11], ⟨279, false, (508449/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [8, 30, 17, 47, 21, 11], ⟨347, true, (176179/1000000)⟩⟩]
def state67 : List Endpoint := [⟨347, true, (176179/1000000)⟩, ⟨279, false, (508449/1000000)⟩, ⟨127, false, (11163/20000)⟩, ⟨257, false, (47931/250000)⟩, ⟨247, true, (102391/500000)⟩, ⟨679, true, (142433/500000)⟩, ⟨179, true, (109627/1000000)⟩, ⟨279, true, (489019/1000000)⟩] ++ kept67
theorem checked67 : replayWithCorners facts clauses kept67 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 3,1, false⟩, [9, 31, 18, 48, 20, 50], ⟨137, false, (99543/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,9, false⟩, [10, 32, 19, 49, 41, 38, 33], ⟨379, false, (429513/1000000)⟩⟩, ⟨.polynomial 46, [13, 37, 52], ⟨123, true, (307319/1000000)⟩⟩, ⟨.polynomial 120, [14, 56, 35], ⟨239, true, (319639/1000000)⟩⟩, ⟨.polynomial 73, [8, 27, 52], ⟨124, true, (827903/1000000)⟩⟩, ⟨.polynomial 87, [9, 12, 39], ⟨249, true, (40263/50000)⟩⟩, ⟨.polynomial 87, [49, 13, 40], ⟨247, false, (46721/200000)⟩⟩, ⟨.polynomial 63, [42, 15, 38], ⟨127, true, (534509/1000000)⟩⟩]
def state68 : List Endpoint := [⟨127, true, (534509/1000000)⟩, ⟨247, false, (46721/200000)⟩, ⟨249, true, (40263/50000)⟩, ⟨124, true, (827903/1000000)⟩, ⟨239, true, (319639/1000000)⟩, ⟨123, true, (307319/1000000)⟩, ⟨379, false, (429513/1000000)⟩, ⟨137, false, (99543/200000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 63, [10, 43, 16], ⟨167, false, (322497/1000000)⟩⟩, ⟨.polynomial 88, [17, 62, 14], ⟨279, true, (494063/1000000)⟩⟩, ⟨.polynomial 88, [11, 18, 63], ⟨679, false, (74813/250000)⟩⟩, ⟨.polynomial 98, [11, 44, 59], ⟨134, true, (81701/125000)⟩⟩, ⟨.polynomial 49, [60, 30, 43], ⟨146, true, (502623/1000000)⟩⟩, ⟨.polynomial 50, [31, 47, 18], ⟨469, true, (126773/250000)⟩⟩, ⟨.polynomial 4, [11, 53, 69, 9, 56], ⟨234, true, (74723/500000)⟩⟩, ⟨.polynomial 121, [0, 5, 11, 19, 58], ⟨237, true, (167/1000)⟩⟩]
def state69 : List Endpoint := [⟨237, true, (167/1000)⟩, ⟨234, true, (74723/500000)⟩, ⟨469, true, (126773/250000)⟩, ⟨146, true, (502623/1000000)⟩, ⟨134, true, (81701/125000)⟩, ⟨679, false, (74813/250000)⟩, ⟨279, true, (494063/1000000)⟩, ⟨167, false, (322497/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def kept70 : List Endpoint := [⟨237, true, (167/1000)⟩, ⟨234, true, (74723/500000)⟩, ⟨469, true, (126773/250000)⟩, ⟨146, true, (502623/1000000)⟩, ⟨134, true, (81701/125000)⟩, ⟨679, false, (74813/250000)⟩, ⟨279, true, (494063/1000000)⟩, ⟨167, false, (322497/1000000)⟩, ⟨127, true, (534509/1000000)⟩, ⟨247, false, (46721/200000)⟩, ⟨249, true, (40263/50000)⟩, ⟨124, true, (827903/1000000)⟩, ⟨379, false, (429513/1000000)⟩, ⟨137, false, (99543/200000)⟩, ⟨279, false, (508449/1000000)⟩, ⟨127, false, (11163/20000)⟩, ⟨257, false, (47931/250000)⟩, ⟨247, true, (102391/500000)⟩, ⟨179, true, (109627/1000000)⟩, ⟨267, true, (116197/1000000)⟩, ⟨146, false, (263593/500000)⟩, ⟨579, true, (152481/1000000)⟩, ⟨169, true, (52707/500000)⟩, ⟨467, true, (110767/1000000)⟩, ⟨135, false, (125579/200000)⟩, ⟨12, true, (15447/125000)⟩, ⟨149, true, (23947/200000)⟩, ⟨249, false, (13032545921/15625000000)⟩, ⟨124, false, (862467927443/1000000000000)⟩, ⟨14, false, (138063/200000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (887009203/1562500000)⟩, ⟨269, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩]
theorem retainChecked70 : references state69 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 17, 18, 19, 20, 22, 24, 25, 30, 33, 34, 35, 46, 52, 59, 60, 62, 63, 64, 66, 67, 68, 69, 72] = some kept70 := by decide +kernel

def steps70 : List Step := [⟨.polynomial 53, [17, 35, 10, 19, 14], ⟨246, true, (55371/250000)⟩⟩, ⟨.polynomial 122, [2, 4, 0, 5, 29], ⟨346, true, (254941/1000000)⟩⟩, ⟨.polynomial 18, [27, 28, 38, 13, 31], ⟨129, true, (13297/100000)⟩⟩, ⟨.polynomial 123, [1, 25, 35, 5, 23], ⟨369, true, (8777/62500)⟩⟩, ⟨.polynomial 124, [4, 25, 10, 37, 16], ⟨257, true, (166263/1000000)⟩⟩, ⟨.polynomial 124, [5, 26, 11, 38, 21], ⟨379, true, (372473/1000000)⟩⟩, ⟨.polynomial 67, [14, 29, 25, 37, 13], ⟨247, true, (108547/500000)⟩⟩, ⟨.polynomial 92, [0, 25, 13, 38, 22], ⟨479, true, (124961/1000000)⟩⟩]
def state70 : List Endpoint := [⟨479, true, (124961/1000000)⟩, ⟨247, true, (108547/500000)⟩, ⟨379, true, (372473/1000000)⟩, ⟨257, true, (166263/1000000)⟩, ⟨369, true, (8777/62500)⟩, ⟨129, true, (13297/100000)⟩, ⟨346, true, (254941/1000000)⟩, ⟨246, true, (55371/250000)⟩] ++ kept70
theorem checked70 : replayWithCorners facts clauses kept70 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 111, [27, 0, 14, 31, 13], ⟨247, true, (57849/250000)⟩⟩, ⟨.polynomial 111, [28, 1, 15, 32, 18], ⟨679, true, (296423/1000000)⟩⟩, ⟨.polynomial 111, [19, 15, 16, 33, 29], ⟨479, false, (16331/125000)⟩⟩, ⟨.polynomial 111, [20, 16, 30, 3, 34], ⟨279, false, (500029/1000000)⟩⟩, ⟨.polynomial 125, [7, 2, 31, 33, 0], ⟨567, true, (33499/250000)⟩⟩, ⟨.polynomial 126, [28, 18, 32, 31, 19], ⟨167, false, (312287/1000000)⟩⟩, ⟨.polynomial 127, [45, 4, 37, 32, 3], ⟨167, true, (303949/1000000)⟩⟩, ⟨.polynomial 127, [4, 1, 46, 5, 38], ⟨179, false, (119461/1000000)⟩⟩]
def state71 : List Endpoint := [⟨179, false, (119461/1000000)⟩, ⟨167, true, (303949/1000000)⟩, ⟨167, false, (312287/1000000)⟩, ⟨567, true, (33499/250000)⟩, ⟨279, false, (500029/1000000)⟩, ⟨479, false, (16331/125000)⟩, ⟨679, true, (296423/1000000)⟩, ⟨247, true, (57849/250000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 128, [3, 34, 37, 1, 21], ⟨157, true, (203961/1000000)⟩⟩, ⟨.polynomial 129, [14, 38, 23, 47, 1], ⟨259, true, (11087/20000)⟩⟩, ⟨.polynomial 130, [0, 8, 53, 39, 6], ⟨569, true, (44623/125000)⟩⟩, ⟨.polynomial 131, [15, 40, 13, 0, 24], ⟨359, true, (257943/500000)⟩⟩, ⟨.polynomial 132, [16, 38, 14, 42, 25], ⟨139, true, (45663/250000)⟩⟩, ⟨.polynomial 93, [55, 12, 4, 22, 54, 32, 34], ⟨245, true, (95973/200000)⟩⟩, ⟨.polynomial 133, [52, 23, 1, 0, 2, 33, 49], ⟨135, true, (63381/100000)⟩⟩]
def state72 : List Endpoint := [⟨135, true, (63381/100000)⟩, ⟨245, true, (95973/200000)⟩, ⟨139, true, (45663/250000)⟩, ⟨359, true, (257943/500000)⟩, ⟨569, true, (44623/125000)⟩, ⟨259, true, (11087/20000)⟩, ⟨157, true, (203961/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRpppmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7))) : False := by
  have hs := signs_hold p hc hbox hEHQ hACP hAPR hBHP hBPS hCFQ
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
  have hb := seeds_hold p hbox hs
  have hstate0 := replayWithCorners_sound hs hx hr hb checked0
  have hstate1 := replayWithCorners_sound hs hx hr hstate0 checked1
  have hstate2 := replayWithCorners_sound hs hx hr hstate1 checked2
  have hstate3 := replayWithCorners_sound hs hx hr hstate2 checked3
  have hstate4 := replayWithCorners_sound hs hx hr hstate3 checked4
  have hstate5 := replayWithCorners_sound hs hx hr hstate4 checked5
  have hstate6 := replayWithCorners_sound hs hx hr hstate5 checked6
  have hkept7 := retain_endpoints hstate6 retainChecked7
  have hstate7 := replayWithCorners_sound hs hx hr hkept7 checked7
  have hstate8 := replayWithCorners_sound hs hx hr hstate7 checked8
  have hstate9 := replayWithCorners_sound hs hx hr hstate8 checked9
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
  have hkept11 := retain_endpoints hstate10 retainChecked11
  have hstate11 := replayWithCorners_sound hs hx hr hkept11 checked11
  have hstate12 := replayWithCorners_sound hs hx hr hstate11 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hkept16 := retain_endpoints hstate15 retainChecked16
  have hstate16 := replayWithCorners_sound hs hx hr hkept16 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hkept21 := retain_endpoints hstate20 retainChecked21
  have hstate21 := replayWithCorners_sound hs hx hr hkept21 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hkept25 := retain_endpoints hstate24 retainChecked25
  have hstate25 := replayWithCorners_sound hs hx hr hkept25 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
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
  have hkept43 := retain_endpoints hstate42 retainChecked43
  have hstate43 := replayWithCorners_sound hs hx hr hkept43 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hkept48 := retain_endpoints hstate47 retainChecked48
  have hstate48 := replayWithCorners_sound hs hx hr hkept48 checked48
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
  have hkept60 := retain_endpoints hstate59 retainChecked60
  have hstate60 := replayWithCorners_sound hs hx hr hkept60 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hkept63 := retain_endpoints hstate62 retainChecked63
  have hstate63 := replayWithCorners_sound hs hx hr hkept63 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hkept67 := retain_endpoints hstate66 retainChecked67
  have hstate67 := replayWithCorners_sound hs hx hr hkept67 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hkept70 := retain_endpoints hstate69 retainChecked70
  have hstate70 := replayWithCorners_sound hs hx hr hkept70 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  exact false_of_endpoints (index := areaIndex (3,5,1))
    (l := 0) (u := 47) (low := (63381/100000)) (high := (125579/200000))
    hstate72 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7))) : False := by
  have hbox := BoundsRpppmp.bounds_hold p hc  hEHQ hACP hAPR hBHP hBPS
  exact Stage0.excluded p hc hbox hEHQ hACP hAPR hBHP hBPS hCFQ

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowx.Rpppmpm
