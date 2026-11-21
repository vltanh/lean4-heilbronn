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

/-! The scalar contradiction of the AB/EF route Rpppmppmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowx.Rpppmppmm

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

def facts : List SFact := [Bracket.fact (2,5,6) true, Bracket.fact (2,5,7) false, Bracket.fact (0,4,7) true, Bracket.fact (7,9,4) false, Bracket.fact (6,9,3) false, Bracket.fact (4,6,0) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,9) true, Bracket.fact (1,6,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,7,9) true, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) true, Bracket.fact (1,7,8) false, Bracket.fact (7,8,9) false] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRpppmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) true :: Bracket.fact (1,7,8) false :: Bracket.fact (7,8,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) false hQRS, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb19 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (4,6,0) false) :: (Bracket.fact (7,8,5) true) :: tb15
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨0, .hull 4, .central false, .hull 3, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht15 (by rfl)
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
  have hf21 : SFact.Holds W (Bracket.fact (2,5,6) true) := by
    have hout : ¬ InTriangle (W 6) (V 5) (V 1) (V 4) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 5 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 5) (j := 1) (k := 4) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.2.1
      rw [← sarea_cycle (V 5) (V 1) (V 4)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 2 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,4,6)) (sg := true) ht21 (by decide)) (Bracket.read_sound (b := (4,5,6)) (sg := true) ht21 (by decide))
    apply Bracket.fact_intro (2,5,6) true
    change 0 < sarea (W 2) (W 5) (W 6)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb22 := (Bracket.fact (2,5,6) true) :: tb21
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    List.forall_mem_cons.mpr ⟨hf21,ht21⟩
  exact ht22

def seeds : List Endpoint := [⟨589, false, (289176486897/500000000000)⟩, ⟨139, false, (64966656017/125000000000)⟩, ⟨359, false, (356809/500000)⟩, ⟨349, false, (787056351047/1000000000000)⟩, ⟨134, false, (427912884013/500000000000)⟩, ⟨345, false, (53784332439/125000000000)⟩, ⟨289, false, (5348597909/6875000000)⟩, ⟨128, false, (19240418647/25000000000)⟩, ⟨259, false, (356809/500000)⟩, ⟨258, false, (304116158583/500000000000)⟩, ⟨125, false, (126110871/156250000)⟩, ⟨249, false, (13032545921/15625000000)⟩, ⟨124, false, (862467927443/1000000000000)⟩, ⟨245, false, (67299825369/125000000000)⟩, ⟨239, false, (253961/500000)⟩, ⟨123, false, (345132999/781250000)⟩, ⟨235, false, (253961/500000)⟩, ⟨234, false, (215445020779/500000000000)⟩, ⟨58, false, (393746358137/500000000000)⟩, ⟨15, false, (117124227357/200000000000)⟩, ⟨14, false, (138063/200000)⟩, ⟨45, false, (303510717279/500000000000)⟩, ⟨38, false, (385473714229/687500000000)⟩, ⟨13, false, (117124227357/200000000000)⟩, ⟨35, false, (848339/1000000)⟩, ⟨34, false, (158415918749/200000000000)⟩, ⟨28, false, (182051047257/343750000000)⟩, ⟨27, false, (279688566507/500000000000)⟩, ⟨25, false, (17072426649/25000000000)⟩, ⟨24, false, (67464822417/100000000000)⟩, ⟨23, false, (15154614753/62500000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨569, true, (96478928871/1000000000000)⟩, ⟨568, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (279/1000)⟩, ⟨135, true, (887009203/1562500000)⟩, ⟨349, true, (212305419373/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (142411632181/250000000000)⟩, ⟨345, true, (151661/1000000)⟩, ⟨279, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (117403143211/250000000000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨69, true, (106159932491/1000000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (125437916357/343750000000)⟩, ⟨49, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (214795258109/500000000000)⟩, ⟨29, true, (81516268681/500000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (75794833541/200000000000)⟩, ⟨24, true, (310351336099/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hbox : BoundsRpppmp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) false (289176486897/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((289176486897/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (64966656017/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((64966656017/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (356809/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((356809/500000))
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
    cap_seed hs (2,5,8) false (304116158583/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((304116158583/500000000000))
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
    cap_seed hs (2,3,5) true (253961/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((253961/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (215445020779/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((215445020779/500000000000))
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
    cap_seed hs (0,2,7) true (279688566507/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 0 2 7 true
              [(1,[1, 9]), (-1,[0, 1]), (1,[0, 8])] ((279688566507/500000000000))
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
    cap_seed hs (0,2,3) true (15154614753/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 0 2 3 true
              [(-1,[0, 1]), (1,[0, 2])] ((15154614753/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,6,9) false (96478928871/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 5 6 9 true
              [(1,[6, 13]), (-1,[6]), (-1,[4, 13]), (-1,[7, 12]), (1,[4, 7]), (1,[12])] ((-96478928871/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (887009203/1562500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-887009203/1562500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (212305419373/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-212305419373/500000000000))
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
    floor_seed hs (3,4,5) true (151661/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-151661/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (117403143211/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-117403143211/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,6,9) true (106159932491/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 0 6 9 false
              [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-106159932491/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (125437916357/343750000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-125437916357/343750000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (75794833541/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-75794833541/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,4) true (310351336099/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-310351336099/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,5,0)]), (-1,[(5,6,7)]), (-1,[(0,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C0

namespace C1
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [[(1,[259]), (-1,[256]), (-1,[569]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (-1,[36, 58]), (1,[38, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [[(-1,[245, 269]), (1,[246, 259]), (-1,[249, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,0,4,1,8⟩
def clause : Clause := [[(1,[34, 138]), (-1,[13, 348]), (-1,[38, 134])]]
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
def rel : Relation := Relation.plucker ⟨4,0,3,8,9⟩
def clause : Clause := [[(-1,[34, 489]), (1,[48, 349]), (-1,[49, 348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨4,2,3,8,9⟩
def clause : Clause := [[(-1,[234, 489]), (1,[248, 349]), (-1,[249, 348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(-1,[25, 357]), (-1,[35, 257]), (1,[57, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨5,2,3,1,7⟩
def clause : Clause := [[(1,[235, 157]), (-1,[125, 357]), (-1,[257, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨7,0,2,4,9⟩
def clause : Clause := [[(-1,[27, 479]), (-1,[47, 279]), (1,[79, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨7,2,3,5,9⟩
def clause : Clause := [[(1,[237, 579]), (-1,[257, 379]), (-1,[279, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 3 2 4 8 9
def clause : Clause := [[(-1,[248, 39]), (-1,[489, 23]), (1,[289, 34]), (-1,[249, 38])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 0 4 2 3 5 7
def clause : Clause := [[(-1,[235, 47]), (-1,[357, 24]), (-1,[257, 34]), (1,[237, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 0 4 3 5 6 7
def clause : Clause := [[(-1,[356, 47]), (-1,[567, 34]), (1,[367, 45]), (-1,[357, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 0 5 3 1 7 8
def clause : Clause := [[(1,[137, 58]), (-1,[178, 35]), (-1,[378, 15]), (-1,[138, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 0 6 2 4 8 9
def clause : Clause := [[(-1,[248, 69]), (-1,[489, 26]), (1,[289, 46]), (-1,[249, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 0 7 2 4 8 9
def clause : Clause := [[(-1,[248, 79]), (-1,[489, 27]), (-1,[289, 47]), (1,[249, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 2 4 3 1 6 9
def clause : Clause := [[(-1,[136, 249]), (-1,[169, 234]), (1,[369, 124]), (-1,[139, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 2 4 1 7 8 9
def clause : Clause := [[(1,[178, 249]), (-1,[789, 124]), (-1,[189, 247]), (-1,[179, 248])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 2 5 0 3 6 8
def clause : Clause := [[(-1,[36, 258]), (1,[368, 25]), (-1,[68, 235]), (-1,[38, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 2 5 0 4 1 7
def clause : Clause := [[(-1,[14, 257]), (-1,[147, 25]), (1,[17, 245]), (-1,[47, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 2 5 0 4 7 9
def clause : Clause := [[(-1,[47, 259]), (-1,[479, 25]), (1,[79, 245]), (-1,[49, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 2 5 4 1 6 7
def clause : Clause := [[(-1,[146, 257]), (1,[167, 245]), (-1,[467, 125]), (-1,[147, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 2 9 0 3 4 8
def clause : Clause := [[(1,[34, 289]), (-1,[348, 29]), (-1,[48, 239]), (-1,[38, 249])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 2 9 0 3 1 6
def clause : Clause := [[(-1,[13, 269]), (-1,[136, 29]), (1,[16, 239]), (-1,[36, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 3 5 2 7 8 9
def clause : Clause := [[(1,[278, 359]), (-1,[789, 235]), (-1,[289, 357]), (-1,[279, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 3 1 0 2 6 9
def clause : Clause := [[(-1,[26, 139]), (-1,[269, 13]), (1,[69, 123]), (-1,[29, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (1,[569, 123]), (-1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 3 1 2 6 7 9
def clause : Clause := [[(-1,[267, 139]), (1,[679, 123]), (-1,[279, 136]), (-1,[269, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 7 9 0 3 5 8
def clause : Clause := [[(-1,[35, 789]), (-1,[358, 79]), (1,[58, 379]), (-1,[38, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [[(-1,[257]), (-1,[278]), (1,[258]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (1,[279]), (-1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(1,[356]), (-1,[367]), (-1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.supportPent (3,8,4,7,0) true
def clause : Clause := [(rel.index facts true).getD []]
end C59

namespace C60
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C60

namespace C61
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C61

namespace C62
def rel : Relation := Relation.supportPent (5,4,8,3,2) false
def clause : Clause := [(rel.index facts true).getD []]
end C62

namespace C63
def rel : Relation := Relation.supportPent (9,7,8,3,2) false
def clause : Clause := [(rel.index facts true).getD []]
end C63

namespace C64
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C64

namespace C65
def terms : SignedPoly := [((-10137/20000),[]), (1,[(1,2,4)]), (1,[(2,6,7)]), (1,[(4,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C65

namespace C66
def terms : SignedPoly := [((-10137/20000),[]), (1,[(9,2,4)]), (1,[(2,6,7)]), (1,[(4,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C66

namespace C67
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [[(1,[27]), (-1,[26]), (-1,[267]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (2,5,8) 7
def clause : Clause := [[(1,[258]), (-1,[257]), (-1,[578]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (2,7,9) 6
def clause : Clause := [[(1,[279]), (-1,[267]), (-1,[679]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (3,5,6) 7
def clause : Clause := [[(1,[356]), (-1,[357]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (4,8,9) 7
def clause : Clause := [[(1,[489]), (-1,[478]), (-1,[789]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨2,4,1,6,9⟩
def clause : Clause := [[(-1,[124, 269]), (-1,[246, 129]), (1,[249, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨2,4,6,7,9⟩
def clause : Clause := [[(1,[246, 279]), (-1,[247, 269]), (-1,[249, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨3,0,5,6,8⟩
def clause : Clause := [[(1,[35, 368]), (-1,[36, 358]), (-1,[38, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨4,2,1,7,9⟩
def clause : Clause := [[(1,[124, 479]), (-1,[247, 149]), (-1,[249, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨5,2,3,7,8⟩
def clause : Clause := [[(1,[235, 578]), (-1,[257, 358]), (-1,[258, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨5,2,3,7,9⟩
def clause : Clause := [[(1,[235, 579]), (-1,[257, 359]), (-1,[259, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 0 6 2 4 1 8
def clause : Clause := [[(-1,[124, 68]), (-1,[148, 26]), (1,[128, 46]), (-1,[248, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 0 6 2 4 1 9
def clause : Clause := [[(1,[124, 69]), (-1,[149, 26]), (-1,[129, 46]), (-1,[249, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 0 6 3 4 8 9
def clause : Clause := [[(-1,[348, 69]), (-1,[489, 36]), (1,[389, 46]), (-1,[349, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 0 7 3 4 5 8
def clause : Clause := [[(1,[345, 78]), (-1,[458, 37]), (-1,[358, 47]), (-1,[348, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 0 7 3 4 8 9
def clause : Clause := [[(-1,[348, 79]), (-1,[489, 37]), (-1,[389, 47]), (1,[349, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 2 6 0 3 7 8
def clause : Clause := [[(1,[37, 268]), (-1,[378, 26]), (-1,[78, 236]), (-1,[38, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.six 3 6 0 5 1 9
def clause : Clause := [[(1,[15, 369]), (-1,[159, 36]), (-1,[19, 356]), (-1,[59, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.six 4 1 0 2 7 9
def clause : Clause := [[(-1,[27, 149]), (-1,[279, 14]), (1,[79, 124]), (-1,[29, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.six 4 7 0 3 5 8
def clause : Clause := [[(-1,[35, 478]), (-1,[358, 47]), (1,[58, 347]), (-1,[38, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.six 7 8 2 3 4 9
def clause : Clause := [[(-1,[234, 789]), (1,[349, 278]), (-1,[249, 378]), (-1,[239, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.six 7 8 2 4 1 9
def clause : Clause := [[(-1,[124, 789]), (-1,[149, 278]), (-1,[129, 478]), (1,[249, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.six 7 9 0 3 4 8
def clause : Clause := [[(-1,[34, 789]), (-1,[348, 79]), (1,[48, 379]), (-1,[38, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.affine (0,3,4,7)
def clause : Clause := [[(-1,[34]), (-1,[47]), (1,[37]), (1,[347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.affine (0,4,6,7)
def clause : Clause := [[(-1,[46]), (1,[67]), (-1,[47]), (1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.affine (4,7,8,9)
def clause : Clause := [[(-1,[478]), (1,[489]), (-1,[479]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [[(-1,[567]), (-1,[578]), (1,[568]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [[(1,[25]), (-1,[26]), (-1,[256]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.plucker ⟨3,0,5,1,8⟩
def clause : Clause := [[(1,[35, 138]), (-1,[13, 358]), (-1,[38, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.plucker ⟨4,2,1,6,7⟩
def clause : Clause := [[(-1,[124, 467]), (-1,[246, 147]), (1,[247, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.plucker ⟨4,2,6,7,9⟩
def clause : Clause := [[(-1,[246, 479]), (1,[247, 469]), (-1,[249, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.plucker ⟨7,2,3,5,8⟩
def clause : Clause := [[(1,[237, 578]), (-1,[257, 378]), (-1,[278, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.six 0 7 3 4 1 8
def clause : Clause := [[(1,[134, 78]), (-1,[148, 37]), (-1,[138, 47]), (-1,[348, 17])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.six 2 5 3 7 8 9
def clause : Clause := [[(-1,[378, 259]), (-1,[789, 235]), (-1,[389, 257]), (1,[379, 258])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.six 2 5 4 6 7 9
def clause : Clause := [[(-1,[467, 259]), (1,[679, 245]), (-1,[479, 256]), (-1,[469, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.six 7 9 0 2 4 1
def clause : Clause := [[(-1,[24, 179]), (1,[124, 79]), (-1,[14, 279]), (-1,[12, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(1,[25]), (-1,[56]), (-1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.plucker ⟨5,2,3,4,7⟩
def clause : Clause := [[(1,[235, 457]), (-1,[245, 357]), (-1,[257, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.plucker ⟨7,0,2,3,5⟩
def clause : Clause := [[(-1,[27, 357]), (-1,[37, 257]), (1,[57, 237])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.six 3 7 0 5 1 9
def clause : Clause := [[(-1,[15, 379]), (-1,[159, 37]), (-1,[19, 357]), (1,[59, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.affine (5,7,8,9)
def clause : Clause := [[(-1,[578]), (1,[589]), (-1,[579]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.fan (5,6,8) 7
def clause : Clause := [[(1,[568]), (-1,[567]), (-1,[678]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.plucker ⟨6,0,3,5,8⟩
def clause : Clause := [[(-1,[36, 568]), (1,[56, 368]), (-1,[68, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.six 0 6 3 4 1 8
def clause : Clause := [[(-1,[134, 68]), (-1,[148, 36]), (1,[138, 46]), (-1,[348, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.six 2 5 3 1 7 8
def clause : Clause := [[(1,[137, 258]), (-1,[178, 235]), (-1,[378, 125]), (-1,[138, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.plucker ⟨7,0,3,4,8⟩
def clause : Clause := [[(-1,[37, 478]), (-1,[47, 378]), (1,[78, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.six 3 5 4 1 7 9
def clause : Clause := [[(-1,[147, 359]), (-1,[179, 345]), (1,[479, 135]), (-1,[149, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C132

namespace C133
def rel : Relation := Relation.plucker ⟨3,0,5,8,9⟩
def clause : Clause := [[(1,[35, 389]), (-1,[38, 359]), (-1,[39, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C133

namespace C134
def rel : Relation := Relation.plucker ⟨3,0,2,5,7⟩
def clause : Clause := [[(-1,[23, 357]), (1,[35, 237]), (-1,[37, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C134

namespace C135
def rel : Relation := Relation.plucker ⟨3,5,1,6,9⟩
def clause : Clause := [[(1,[135, 369]), (-1,[356, 139]), (-1,[359, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C135

namespace C136
def rel : Relation := Relation.six 4 7 3 5 1 9
def clause : Clause := [[(1,[135, 479]), (-1,[159, 347]), (-1,[139, 457]), (-1,[359, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C136

namespace C137
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C137

namespace C138
def rel : Relation := Relation.affine (4,5,6,7)
def clause : Clause := [[(1,[456]), (-1,[467]), (-1,[457]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C138

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause, C137.clause, C138.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨signed_clause hs C0.terms (by
      have hS := p.triangle_spread (i := 2) (j := 5) (k := 0) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 5) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 5) (c := 0) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 5)|+|sarea (W 6) (W 7) (W 0)| ≤ sarea (W 3) (W 5) (W 0) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 5) := Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 0) := Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C0.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 5) (W 6) (W 7),sarea_cycle (W 0) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,8,4,7,0) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,4,8,3,2) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,7,8,3,2) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C64.terms (by
      have h := p.upper_area.2
      norm_num [C64.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C65.terms (by
      have hS := p.triangle_spread (i := 7) (j := 1) (k := 4) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 1) (b := 2) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 2) (c := 4) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 2)|+|sarea (W 6) (W 7) (W 4)| ≤ sarea (W 1) (W 2) (W 4) at hS
      have hb : sarea (W 6) (W 7) (W 2) < 0 := Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C65.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 2) (W 6) (W 7),sarea_cycle (W 4) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C66.terms (by
      have hS := p.triangle_spread (i := 6) (j := 1) (k := 4) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 9) (b := 2) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 2) (c := 4) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 2)|+|sarea (W 6) (W 7) (W 4)| ≤ sarea (W 9) (W 2) (W 4) at hS
      have hb : sarea (W 6) (W 7) (W 2) < 0 := Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C66.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 2) (W 6) (W 7),sarea_cycle (W 4) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel false (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel false (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel false (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel false (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel false (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel false (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel true (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel false (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel false (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel false (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel false (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel false (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel true (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel true (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel true (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel false (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel true (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel true (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel true (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel false (by decide) (by decide +kernel)),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel false (by decide) (by decide +kernel)),
    (by rw [← C134.index_eq]; exact equation_clause hs C134.rel false (by decide) (by decide +kernel)),
    (by rw [← C135.index_eq]; exact equation_clause hs C135.rel false (by decide) (by decide +kernel)),
    (by rw [← C136.index_eq]; exact equation_clause hs C136.rel false (by decide) (by decide +kernel)),
    (by rw [← C137.index_eq]; exact equation_clause hs C137.rel true (by decide) (by decide +kernel)),
    (by rw [← C138.index_eq]; exact equation_clause hs C138.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [24, 39], ⟨67, false, (248489/1000000)⟩⟩, ⟨.polynomial 1, [91, 81, 54], ⟨39, true, (292159/1000000)⟩⟩, ⟨.polynomial 2, [18, 70, 57], ⟨237, false, (160961/500000)⟩⟩, ⟨.polynomial 3, [16, 71, 53], ⟨247, false, (352399/1000000)⟩⟩, ⟨.polynomial 4, [73, 67, 41], ⟨259, true, (141239/500000)⟩⟩, ⟨.polynomial 5, [97, 86, 95, 89, 27], ⟨56, true, (87819/500000)⟩⟩, ⟨.polynomial 6, [84, 78, 82, 79, 13], ⟨234, true, (14697/125000)⟩⟩, ⟨.polynomial 7, [81, 70, 78, 76, 15], ⟨246, true, (126803/1000000)⟩⟩]
def state0 : List Endpoint := [⟨246, true, (126803/1000000)⟩, ⟨234, true, (14697/125000)⟩, ⟨56, true, (87819/500000)⟩, ⟨259, true, (141239/500000)⟩, ⟨247, false, (352399/1000000)⟩, ⟨237, false, (160961/500000)⟩, ⟨39, true, (292159/1000000)⟩, ⟨67, false, (248489/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [100, 67, 97, 69, 33], ⟨358, true, (16863/125000)⟩⟩, ⟨.polynomial 9, [100, 68, 98, 69, 34], ⟨138, true, (3647/15625)⟩⟩, ⟨.polynomial 10, [110, 56, 96, 83, 30], ⟨247, true, (135307/1000000)⟩⟩, ⟨.polynomial 11, [104, 57, 97, 71, 31], ⟨347, true, (67309/500000)⟩⟩, ⟨.polynomial 12, [105, 53, 97, 71, 15], ⟨48, true, (741/4000)⟩⟩, ⟨.polynomial 13, [6, 54, 84, 72, 16], ⟨248, true, (123683/1000000)⟩⟩, ⟨.polynomial 14, [113, 69, 106, 82, 30], ⟨57, true, (9823/50000)⟩⟩, ⟨.polynomial 15, [85, 70, 83, 72, 31], ⟨157, true, (23741/125000)⟩⟩]
def state1 : List Endpoint := [⟨157, true, (23741/125000)⟩, ⟨57, true, (9823/50000)⟩, ⟨248, true, (123683/1000000)⟩, ⟨48, true, (741/4000)⟩, ⟨347, true, (67309/500000)⟩, ⟨247, true, (135307/1000000)⟩, ⟨138, true, (3647/15625)⟩, ⟨358, true, (16863/125000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [114, 61, 99, 89, 36], ⟨129, true, (4241/40000)⟩⟩, ⟨.polynomial 17, [108, 57, 100, 74, 18], ⟨15, true, (9469/62500)⟩⟩, ⟨.polynomial 17, [109, 58, 101, 75, 37], ⟨139, true, (67229/500000)⟩⟩, ⟨.polynomial 18, [115, 61, 105, 81, 15], ⟨79, true, (147259/1000000)⟩⟩, ⟨.polynomial 19, [88, 71, 82, 75, 17], ⟨579, true, (107467/1000000)⟩⟩, ⟨.polynomial 20, [92, 61, 4, 69, 29], ⟨149, true, (5213/50000)⟩⟩, ⟨.polynomial 21, [8, 20, 63, 123, 93, 111, 47], ⟨289, true, (322831/1000000)⟩⟩, ⟨.polynomial 22, [102, 109, 78, 123, 91, 116, 44], ⟨237, true, (156109/1000000)⟩⟩]
def state2 : List Endpoint := [⟨237, true, (156109/1000000)⟩, ⟨289, true, (322831/1000000)⟩, ⟨149, true, (5213/50000)⟩, ⟨579, true, (107467/1000000)⟩, ⟨79, true, (147259/1000000)⟩, ⟨139, true, (67229/500000)⟩, ⟨15, true, (9469/62500)⟩, ⟨129, true, (4241/40000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [80, 110, 63, 117, 79, 111, 45], ⟨367, true, (122809/1000000)⟩⟩, ⟨.polynomial 24, [59, 117, 77, 7, 15, 10, 43], ⟨137, true, (494/3125)⟩⟩, ⟨.polynomial 25, [12, 106, 67, 123, 97, 107, 32], ⟨46, true, (13319/100000)⟩⟩, ⟨.polynomial 26, [13, 7, 68, 123, 4, 113, 38], ⟨78, true, (151157/1000000)⟩⟩, ⟨.polynomial 27, [82, 99, 63, 21, 9, 20, 40], ⟨369, true, (1341/12500)⟩⟩, ⟨.polynomial 28, [60, 102, 61, 18, 62, 15, 40], ⟨178, true, (53129/500000)⟩⟩, ⟨.polynomial 29, [120, 97, 111, 109, 119, 99, 58], ⟨368, true, (56993/500000)⟩⟩, ⟨.polynomial 30, [119, 99, 77, 130, 117, 101, 44], ⟨17, true, (194773/1000000)⟩⟩]
def state3 : List Endpoint := [⟨17, true, (194773/1000000)⟩, ⟨368, true, (56993/500000)⟩, ⟨178, true, (53129/500000)⟩, ⟨369, true, (1341/12500)⟩, ⟨78, true, (151157/1000000)⟩, ⟨46, true, (13319/100000)⟩, ⟨137, true, (494/3125)⟩, ⟨367, true, (122809/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [118, 27, 74, 131, 117, 100, 45], ⟨79, true, (10153/62500)⟩⟩, ⟨.polynomial 32, [80, 101, 77, 103, 79, 102, 46], ⟨167, true, (1163/8000)⟩⟩, ⟨.polynomial 33, [93, 128, 21, 109, 123, 105, 59], ⟨289, true, (164423/500000)⟩⟩, ⟨.polynomial 34, [126, 98, 89, 129, 125, 18, 49], ⟨16, true, (25087/250000)⟩⟩, ⟨.polynomial 35, [67, 115, 1, 91, 98, 27, 38], ⟨278, true, (65979/500000)⟩⟩, ⟨.polynomial 36, [134, 18, 100, 128, 131, 91, 52], ⟨69, true, (1517/12500)⟩⟩, ⟨.polynomial 37, [107, 19, 101, 95, 33, 92, 53], ⟨569, true, (207279/1000000)⟩⟩, ⟨.polynomial 38, [104, 20, 101, 93, 102, 13, 54], ⟨679, true, (60159/500000)⟩⟩]
def state4 : List Endpoint := [⟨679, true, (60159/500000)⟩, ⟨569, true, (207279/1000000)⟩, ⟨69, true, (1517/12500)⟩, ⟨278, true, (65979/500000)⟩, ⟨16, true, (25087/250000)⟩, ⟨289, true, (164423/500000)⟩, ⟨167, true, (1163/8000)⟩, ⟨79, true, (10153/62500)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨679, true, (60159/500000)⟩, ⟨569, true, (207279/1000000)⟩, ⟨69, true, (1517/12500)⟩, ⟨278, true, (65979/500000)⟩, ⟨16, true, (25087/250000)⟩, ⟨167, true, (1163/8000)⟩, ⟨79, true, (10153/62500)⟩, ⟨17, true, (194773/1000000)⟩, ⟨368, true, (56993/500000)⟩, ⟨178, true, (53129/500000)⟩, ⟨369, true, (1341/12500)⟩, ⟨78, true, (151157/1000000)⟩, ⟨46, true, (13319/100000)⟩, ⟨367, true, (122809/1000000)⟩, ⟨237, true, (156109/1000000)⟩, ⟨149, true, (5213/50000)⟩, ⟨579, true, (107467/1000000)⟩, ⟨139, true, (67229/500000)⟩, ⟨129, true, (4241/40000)⟩, ⟨157, true, (23741/125000)⟩, ⟨57, true, (9823/50000)⟩, ⟨248, true, (123683/1000000)⟩, ⟨48, true, (741/4000)⟩, ⟨347, true, (67309/500000)⟩, ⟨247, true, (135307/1000000)⟩, ⟨138, true, (3647/15625)⟩, ⟨358, true, (16863/125000)⟩, ⟨246, true, (126803/1000000)⟩, ⟨56, true, (87819/500000)⟩, ⟨237, false, (160961/500000)⟩, ⟨67, false, (248489/1000000)⟩, ⟨589, false, (289176486897/500000000000)⟩, ⟨359, false, (356809/500000)⟩, ⟨349, false, (787056351047/1000000000000)⟩, ⟨134, false, (427912884013/500000000000)⟩, ⟨345, false, (53784332439/125000000000)⟩, ⟨128, false, (19240418647/25000000000)⟩, ⟨259, false, (356809/500000)⟩, ⟨258, false, (304116158583/500000000000)⟩, ⟨125, false, (126110871/156250000)⟩, ⟨249, false, (13032545921/15625000000)⟩, ⟨124, false, (862467927443/1000000000000)⟩, ⟨245, false, (67299825369/125000000000)⟩, ⟨239, false, (253961/500000)⟩, ⟨123, false, (345132999/781250000)⟩, ⟨235, false, (253961/500000)⟩, ⟨234, false, (215445020779/500000000000)⟩, ⟨58, false, (393746358137/500000000000)⟩, ⟨15, false, (117124227357/200000000000)⟩, ⟨14, false, (138063/200000)⟩, ⟨45, false, (303510717279/500000000000)⟩, ⟨38, false, (385473714229/687500000000)⟩, ⟨13, false, (117124227357/200000000000)⟩, ⟨35, false, (848339/1000000)⟩, ⟨34, false, (158415918749/200000000000)⟩, ⟨28, false, (182051047257/343750000000)⟩, ⟨27, false, (279688566507/500000000000)⟩, ⟨25, false, (17072426649/25000000000)⟩, ⟨24, false, (67464822417/100000000000)⟩, ⟨23, false, (15154614753/62500000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨568, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (887009203/1562500000)⟩, ⟨349, true, (212305419373/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (142411632181/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (117403143211/250000000000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨29, true, (81516268681/500000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (75794833541/200000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 18, 19, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 34, 37, 39, 40, 42, 43, 44, 45, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 76, 78, 79, 80, 81, 82, 83, 86, 88, 89, 90, 94, 95, 97, 98, 99, 100, 103, 104, 105, 106, 108, 109, 110, 111, 113, 116, 117, 121, 122, 123, 126, 129, 130, 132, 134, 135, 137, 138, 139, 141] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [95, 60, 26, 6, 93, 16, 47], ⟨379, true, (147861/1000000)⟩⟩, ⟨.polynomial 40, [99, 13, 28], ⟨24, true, (352993/1000000)⟩⟩, ⟨.polynomial 41, [55, 22, 75], ⟨37, false, (558879/1000000)⟩⟩, ⟨.polynomial 42, [97, 7, 75], ⟨13, true, (71587/250000)⟩⟩, ⟨.polynomial 43, [98, 94, 17], ⟨37, true, (308809/1000000)⟩⟩, ⟨.polynomial 44, [99, 94, 13], ⟨38, true, (149993/500000)⟩⟩, ⟨.polynomial 45, [100, 8, 16], ⟨39, true, (8041/25000)⟩⟩, ⟨.polynomial 46, [99, 14, 75], ⟨14, true, (380773/1000000)⟩⟩]
def state5 : List Endpoint := [⟨14, true, (380773/1000000)⟩, ⟨39, true, (8041/25000)⟩, ⟨38, true, (149993/500000)⟩, ⟨37, true, (308809/1000000)⟩, ⟨13, true, (71587/250000)⟩, ⟨37, false, (558879/1000000)⟩, ⟨24, true, (352993/1000000)⟩, ⟨379, true, (147861/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 47, [100, 14, 74], ⟨49, true, (10889/31250)⟩⟩, ⟨.polynomial 48, [29, 20, 70], ⟨58, true, (440617/1000000)⟩⟩, ⟨.polynomial 49, [24, 92, 83], ⟨235, true, (342109/1000000)⟩⟩, ⟨.polynomial 50, [99, 89, 21], ⟨239, true, (1833/6250)⟩⟩, ⟨.polynomial 51, [36, 94, 83], ⟨245, true, (321307/1000000)⟩⟩, ⟨.polynomial 52, [96, 91, 14], ⟨259, true, (393279/1000000)⟩⟩, ⟨.polynomial 53, [96, 17, 75], ⟨258, true, (158979/500000)⟩⟩, ⟨.polynomial 54, [96, 95, 20], ⟨127, true, (2651/8000)⟩⟩]
def state6 : List Endpoint := [⟨127, true, (2651/8000)⟩, ⟨258, true, (158979/500000)⟩, ⟨259, true, (393279/1000000)⟩, ⟨245, true, (321307/1000000)⟩, ⟨239, true, (1833/6250)⟩, ⟨235, true, (342109/1000000)⟩, ⟨58, true, (440617/1000000)⟩, ⟨49, true, (10889/31250)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 55, [96, 94, 16], ⟨279, true, (153159/500000)⟩⟩, ⟨.polynomial 56, [90, 30, 80], ⟨356, true, (308809/1000000)⟩⟩, ⟨.polynomial 57, [91, 17, 34], ⟨359, true, (43541/125000)⟩⟩, ⟨.polynomial 58, [87, 86, 28], ⟨148, true, (146129/500000)⟩⟩, ⟨.polynomial 59, [14, 17], ⟨378, true, (136099/1000000)⟩⟩, ⟨.polynomial 60, [13, 71], ⟨15, true, (9677/62500)⟩⟩, ⟨.polynomial 61, [11, 64], ⟨234, true, (162059/1000000)⟩⟩, ⟨.polynomial 62, [10, 68], ⟨345, true, (161777/1000000)⟩⟩]
def state7 : List Endpoint := [⟨345, true, (161777/1000000)⟩, ⟨234, true, (162059/1000000)⟩, ⟨15, true, (9677/62500)⟩, ⟨378, true, (136099/1000000)⟩, ⟨148, true, (146129/500000)⟩, ⟨359, true, (43541/125000)⟩, ⟨356, true, (308809/1000000)⟩, ⟨279, true, (153159/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 63, [7, 67], ⟨379, true, (15423/100000)⟩⟩, ⟨.polynomial 64, [1], ⟨135, false, (838223/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [82, 106, 116, 124, 20, 113, 5], ⟨368, true, (67289/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [82, 106, 116, 125, 19, 113, 7], ⟨146, true, (94587/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [83, 107, 117, 126, 19, 113, 93], ⟨469, true, (36407/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [84, 108, 118, 127, 36, 13, 38], ⟨167, true, (40333/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [83, 12, 58, 124, 121, 47, 94], ⟨169, true, (101583/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [84, 104, 51, 26, 53, 107, 101], ⟨478, true, (12889/125000)⟩⟩]
def state8 : List Endpoint := [⟨478, true, (12889/125000)⟩, ⟨169, true, (101583/1000000)⟩, ⟨167, true, (40333/250000)⟩, ⟨469, true, (36407/100000)⟩, ⟨146, true, (94587/250000)⟩, ⟨368, true, (67289/500000)⟩, ⟨135, false, (838223/1000000)⟩, ⟨379, true, (15423/100000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [84, 104, 36, 126, 54, 108, 12], ⟨468, true, (139293/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [84, 6, 122, 127, 128, 23], ⟨56, true, (37639/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [85, 7, 123, 128, 126, 57, 2], ⟨467, true, (5079/50000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,8, false⟩, [85, 106, 55, 127, 132, 56, 20], ⟨278, true, (88621/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [86, 107, 56, 128, 125, 3, 98], ⟨678, true, (136479/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [86, 105, 44, 129, 35, 123], ⟨247, true, (35263/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [87, 106, 45, 130, 32, 114, 63], ⟨378, true, (139801/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,2, true⟩, [84, 112, 121, 53, 98, 96], ⟨27, false, (477219/1000000)⟩⟩]
def state9 : List Endpoint := [⟨27, false, (477219/1000000)⟩, ⟨378, true, (139801/1000000)⟩, ⟨247, true, (35263/250000)⟩, ⟨678, true, (136479/1000000)⟩, ⟨278, true, (88621/500000)⟩, ⟨467, true, (5079/50000)⟩, ⟨56, true, (37639/200000)⟩, ⟨468, true, (139293/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨27, false, (477219/1000000)⟩, ⟨378, true, (139801/1000000)⟩, ⟨247, true, (35263/250000)⟩, ⟨678, true, (136479/1000000)⟩, ⟨278, true, (88621/500000)⟩, ⟨467, true, (5079/50000)⟩, ⟨56, true, (37639/200000)⟩, ⟨169, true, (101583/1000000)⟩, ⟨167, true, (40333/250000)⟩, ⟨469, true, (36407/100000)⟩, ⟨146, true, (94587/250000)⟩, ⟨368, true, (67289/500000)⟩, ⟨135, false, (838223/1000000)⟩, ⟨379, true, (15423/100000)⟩, ⟨345, true, (161777/1000000)⟩, ⟨234, true, (162059/1000000)⟩, ⟨15, true, (9677/62500)⟩, ⟨359, true, (43541/125000)⟩, ⟨356, true, (308809/1000000)⟩, ⟨279, true, (153159/500000)⟩, ⟨259, true, (393279/1000000)⟩, ⟨239, true, (1833/6250)⟩, ⟨235, true, (342109/1000000)⟩, ⟨49, true, (10889/31250)⟩, ⟨14, true, (380773/1000000)⟩, ⟨39, true, (8041/25000)⟩, ⟨38, true, (149993/500000)⟩, ⟨13, true, (71587/250000)⟩, ⟨69, true, (1517/12500)⟩, ⟨178, true, (53129/500000)⟩, ⟨369, true, (1341/12500)⟩, ⟨46, true, (13319/100000)⟩, ⟨237, true, (156109/1000000)⟩, ⟨149, true, (5213/50000)⟩, ⟨139, true, (67229/500000)⟩, ⟨129, true, (4241/40000)⟩, ⟨157, true, (23741/125000)⟩, ⟨347, true, (67309/500000)⟩, ⟨246, true, (126803/1000000)⟩, ⟨237, false, (160961/500000)⟩, ⟨67, false, (248489/1000000)⟩, ⟨589, false, (289176486897/500000000000)⟩, ⟨359, false, (356809/500000)⟩, ⟨349, false, (787056351047/1000000000000)⟩, ⟨134, false, (427912884013/500000000000)⟩, ⟨345, false, (53784332439/125000000000)⟩, ⟨128, false, (19240418647/25000000000)⟩, ⟨259, false, (356809/500000)⟩, ⟨258, false, (304116158583/500000000000)⟩, ⟨125, false, (126110871/156250000)⟩, ⟨249, false, (13032545921/15625000000)⟩, ⟨124, false, (862467927443/1000000000000)⟩, ⟨245, false, (67299825369/125000000000)⟩, ⟨239, false, (253961/500000)⟩, ⟨123, false, (345132999/781250000)⟩, ⟨235, false, (253961/500000)⟩, ⟨234, false, (215445020779/500000000000)⟩, ⟨58, false, (393746358137/500000000000)⟩, ⟨15, false, (117124227357/200000000000)⟩, ⟨14, false, (138063/200000)⟩, ⟨45, false, (303510717279/500000000000)⟩, ⟨38, false, (385473714229/687500000000)⟩, ⟨13, false, (117124227357/200000000000)⟩, ⟨35, false, (848339/1000000)⟩, ⟨34, false, (158415918749/200000000000)⟩, ⟨28, false, (182051047257/343750000000)⟩, ⟨24, false, (67464822417/100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (887009203/1562500000)⟩, ⟨349, true, (212305419373/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (142411632181/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (117403143211/250000000000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨29, true, (81516268681/500000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (75794833541/200000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 22, 23, 26, 28, 29, 31, 32, 33, 34, 36, 42, 49, 50, 52, 54, 55, 57, 58, 59, 63, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 98, 100, 101, 103, 104, 105, 106, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 131, 132, 134, 135, 136, 137, 138, 139, 140, 141] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 0,3, true⟩, [55, 78, 86, 32, 103, 63], ⟨37, false, (520651/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,8, true⟩, [56, 79, 87, 33, 100, 27, 58], ⟨78, false, (393103/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 2,4, true⟩, [57, 80, 88, 34, 17, 54], ⟨247, false, (155783/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 2,1, false⟩, [58, 81, 89, 35, 57, 52], ⟨127, false, (148109/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 2,9, false⟩, [59, 82, 90, 36, 57, 51], ⟨279, false, (545293/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 3,9, false⟩, [60, 83, 91, 37, 26, 47], ⟨379, false, (199297/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,9, false⟩, [61, 84, 92, 38, 26, 23], ⟨579, true, (135787/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [62, 85, 93, 39, 42, 41, 77], ⟨179, true, (4119/40000)⟩⟩]
def state10 : List Endpoint := [⟨179, true, (4119/40000)⟩, ⟨579, true, (135787/1000000)⟩, ⟨379, false, (199297/500000)⟩, ⟨279, false, (545293/1000000)⟩, ⟨127, false, (148109/250000)⟩, ⟨247, false, (155783/500000)⟩, ⟨78, false, (393103/1000000)⟩, ⟨37, false, (520651/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [62, 85, 93, 100, 27, 21, 0], ⟨679, true, (39143/250000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [62, 39, 92, 101, 110, 36, 103], ⟨16, true, (128401/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [61, 20, 95, 48, 30, 84, 80], ⟨569, true, (112363/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [61, 20, 94, 49, 101, 46], ⟨126, true, (93499/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [62, 84, 31, 14, 113, 36, 106], ⟨17, true, (49671/250000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 3,4, true⟩, [61, 81, 17, 99, 69, 58, 94], ⟨347, false, (350607/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [10, 22, 98, 2, 29, 96, 51], ⟨346, true, (210381/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 0,4, false⟩, [10, 6, 98, 99, 81, 110, 38], ⟨46, false, (92309/250000)⟩⟩]
def state11 : List Endpoint := [⟨46, false, (92309/250000)⟩, ⟨346, true, (210381/1000000)⟩, ⟨347, false, (350607/1000000)⟩, ⟨17, true, (49671/250000)⟩, ⟨126, true, (93499/1000000)⟩, ⟨569, true, (112363/500000)⟩, ⟨16, true, (128401/1000000)⟩, ⟨679, true, (39143/250000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(2,7,9), 6, 2,4, false⟩, [11, 7, 99, 100, 18, 105], ⟨246, true, (71209/500000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 3,9, true⟩, [12, 8, 100, 101, 70, 30], ⟨369, false, (154183/500000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 4,7, true⟩, [13, 9, 101, 102, 15, 90], ⟨467, false, (18943/100000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 4,8, true⟩, [61, 12, 32, 97, 100, 94, 90], ⟨478, true, (117239/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [61, 87, 13, 88, 117, 46, 45], ⟨37, true, (183413/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,6, false⟩, [62, 88, 14, 89, 27, 114, 49], ⟨67, true, (112867/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 2,3, false⟩, [63, 89, 15, 90, 44, 113, 43], ⟨237, true, (82631/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [64, 90, 16, 91, 41, 34, 53], ⟨367, true, (29219/200000)⟩⟩]
def state12 : List Endpoint := [⟨367, true, (29219/200000)⟩, ⟨237, true, (82631/500000)⟩, ⟨67, true, (112867/1000000)⟩, ⟨37, true, (183413/500000)⟩, ⟨478, true, (117239/1000000)⟩, ⟨467, false, (18943/100000)⟩, ⟨369, false, (154183/500000)⟩, ⟨246, true, (71209/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 0, [2, 93], ⟨35, true, (712717/1000000)⟩⟩, ⟨.polynomial 65, [109, 30], ⟨124, true, (70143/100000)⟩⟩, ⟨.polynomial 66, [110, 31], ⟨249, true, (70143/100000)⟩⟩, ⟨.polynomial 67, [127, 58, 10], ⟨24, true, (11519/31250)⟩⟩, ⟨.polynomial 68, [128, 6, 112], ⟨27, true, (298867/1000000)⟩⟩, ⟨.polynomial 69, [125, 60, 14], ⟨34, true, (436571/1000000)⟩⟩, ⟨.polynomial 70, [126, 20, 107], ⟨13, true, (314401/1000000)⟩⟩, ⟨.polynomial 71, [127, 124, 42], ⟨38, true, (160289/500000)⟩⟩]
def state13 : List Endpoint := [⟨38, true, (160289/500000)⟩, ⟨13, true, (314401/1000000)⟩, ⟨34, true, (436571/1000000)⟩, ⟨27, true, (298867/1000000)⟩, ⟨24, true, (11519/31250)⟩, ⟨249, true, (70143/100000)⟩, ⟨124, true, (70143/100000)⟩, ⟨35, true, (712717/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨38, true, (160289/500000)⟩, ⟨13, true, (314401/1000000)⟩, ⟨34, true, (436571/1000000)⟩, ⟨27, true, (298867/1000000)⟩, ⟨24, true, (11519/31250)⟩, ⟨249, true, (70143/100000)⟩, ⟨124, true, (70143/100000)⟩, ⟨35, true, (712717/1000000)⟩, ⟨367, true, (29219/200000)⟩, ⟨237, true, (82631/500000)⟩, ⟨67, true, (112867/1000000)⟩, ⟨37, true, (183413/500000)⟩, ⟨478, true, (117239/1000000)⟩, ⟨467, false, (18943/100000)⟩, ⟨369, false, (154183/500000)⟩, ⟨246, true, (71209/500000)⟩, ⟨46, false, (92309/250000)⟩, ⟨347, false, (350607/1000000)⟩, ⟨17, true, (49671/250000)⟩, ⟨569, true, (112363/500000)⟩, ⟨16, true, (128401/1000000)⟩, ⟨679, true, (39143/250000)⟩, ⟨579, true, (135787/1000000)⟩, ⟨379, false, (199297/500000)⟩, ⟨279, false, (545293/1000000)⟩, ⟨127, false, (148109/250000)⟩, ⟨247, false, (155783/500000)⟩, ⟨78, false, (393103/1000000)⟩, ⟨37, false, (520651/1000000)⟩, ⟨27, false, (477219/1000000)⟩, ⟨378, true, (139801/1000000)⟩, ⟨247, true, (35263/250000)⟩, ⟨678, true, (136479/1000000)⟩, ⟨278, true, (88621/500000)⟩, ⟨467, true, (5079/50000)⟩, ⟨169, true, (101583/1000000)⟩, ⟨146, true, (94587/250000)⟩, ⟨135, false, (838223/1000000)⟩, ⟨379, true, (15423/100000)⟩, ⟨345, true, (161777/1000000)⟩, ⟨234, true, (162059/1000000)⟩, ⟨15, true, (9677/62500)⟩, ⟨239, true, (1833/6250)⟩, ⟨178, true, (53129/500000)⟩, ⟨149, true, (5213/50000)⟩, ⟨129, true, (4241/40000)⟩, ⟨157, true, (23741/125000)⟩, ⟨237, false, (160961/500000)⟩, ⟨67, false, (248489/1000000)⟩, ⟨589, false, (289176486897/500000000000)⟩, ⟨359, false, (356809/500000)⟩, ⟨349, false, (787056351047/1000000000000)⟩, ⟨134, false, (427912884013/500000000000)⟩, ⟨345, false, (53784332439/125000000000)⟩, ⟨128, false, (19240418647/25000000000)⟩, ⟨259, false, (356809/500000)⟩, ⟨258, false, (304116158583/500000000000)⟩, ⟨249, false, (13032545921/15625000000)⟩, ⟨124, false, (862467927443/1000000000000)⟩, ⟨245, false, (67299825369/125000000000)⟩, ⟨239, false, (253961/500000)⟩, ⟨123, false, (345132999/781250000)⟩, ⟨235, false, (253961/500000)⟩, ⟨234, false, (215445020779/500000000000)⟩, ⟨58, false, (393746358137/500000000000)⟩, ⟨15, false, (117124227357/200000000000)⟩, ⟨14, false, (138063/200000)⟩, ⟨45, false, (303510717279/500000000000)⟩, ⟨38, false, (385473714229/687500000000)⟩, ⟨13, false, (117124227357/200000000000)⟩, ⟨35, false, (848339/1000000)⟩, ⟨34, false, (158415918749/200000000000)⟩, ⟨28, false, (182051047257/343750000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (887009203/1562500000)⟩, ⟨349, true, (212305419373/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (142411632181/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (117403143211/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨29, true, (81516268681/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (75794833541/200000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 39, 42, 44, 45, 46, 47, 48, 53, 61, 65, 67, 68, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 118, 119, 120, 123, 124, 125, 126, 127, 128, 130, 132, 133, 134, 135] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 72, [97, 18, 78], ⟨14, true, (96171/250000)⟩⟩, ⟨.polynomial 2, [10, 91, 84], ⟨235, true, (175631/500000)⟩⟩, ⟨.polynomial 73, [92, 35, 76], ⟨258, true, (181621/500000)⟩⟩, ⟨.polynomial 4, [94, 91, 22], ⟨259, true, (205363/500000)⟩⟩, ⟨.polynomial 74, [93, 92, 25], ⟨279, true, (85643/250000)⟩⟩, ⟨.polynomial 75, [88, 13, 80], ⟨356, true, (66419/200000)⟩⟩, ⟨.polynomial 76, [89, 44, 28], ⟨359, true, (383017/1000000)⟩⟩, ⟨.polynomial 77, [85, 19, 50], ⟨148, true, (316497/1000000)⟩⟩]
def state14 : List Endpoint := [⟨148, true, (316497/1000000)⟩, ⟨359, true, (383017/1000000)⟩, ⟨356, true, (66419/200000)⟩, ⟨279, true, (85643/250000)⟩, ⟨259, true, (205363/500000)⟩, ⟨258, true, (181621/500000)⟩, ⟨235, true, (175631/500000)⟩, ⟨14, true, (96171/250000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 78, [20, 85, 81], ⟨489, true, (303239/1000000)⟩⟩, ⟨.polynomial 79, [15, 97, 24, 54, 66], ⟨126, true, (12039/125000)⟩⟩, ⟨.polynomial 80, [41, 98, 15, 99, 34], ⟨246, true, (28737/200000)⟩⟩, ⟨.polynomial 8, [18, 97, 11, 50, 82], ⟨358, true, (149157/1000000)⟩⟩, ⟨.polynomial 81, [110, 0, 12, 6, 82], ⟨368, true, (70923/500000)⟩⟩, ⟨.polynomial 10, [17, 91, 110, 19, 79], ⟨247, true, (36039/250000)⟩⟩, ⟨.polynomial 13, [54, 5, 19, 100, 65], ⟨248, true, (3633/25000)⟩⟩, ⟨.polynomial 82, [1, 59, 20, 93, 73], ⟨479, true, (93061/1000000)⟩⟩]
def state15 : List Endpoint := [⟨479, true, (93061/1000000)⟩, ⟨248, true, (3633/25000)⟩, ⟨247, true, (36039/250000)⟩, ⟨368, true, (70923/500000)⟩, ⟨358, true, (149157/1000000)⟩, ⟨246, true, (28737/200000)⟩, ⟨126, true, (12039/125000)⟩, ⟨489, true, (303239/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 14, [118, 99, 23, 106, 78], ⟨57, true, (199887/1000000)⟩⟩, ⟨.polynomial 83, [24, 93, 58, 10, 54], ⟨59, true, (2341/15625)⟩⟩, ⟨.polynomial 84, [108, 6, 15, 101, 80], ⟨578, true, (93819/1000000)⟩⟩, ⟨.polynomial 85, [109, 12, 15, 102, 81], ⟨579, true, (145333/1000000)⟩⟩, ⟨.polynomial 16, [121, 64, 116, 26, 86], ⟨129, true, (108543/1000000)⟩⟩, ⟨.polynomial 17, [22, 97, 117, 105, 86], ⟨139, true, (1751/12500)⟩⟩, ⟨.polynomial 18, [25, 6, 119, 17, 48], ⟨79, true, (191523/1000000)⟩⟩, ⟨.polynomial 20, [28, 99, 2, 102, 78], ⟨149, true, (105557/1000000)⟩⟩]
def state16 : List Endpoint := [⟨149, true, (105557/1000000)⟩, ⟨79, true, (191523/1000000)⟩, ⟨139, true, (1751/12500)⟩, ⟨129, true, (108543/1000000)⟩, ⟨579, true, (145333/1000000)⟩, ⟨578, true, (93819/1000000)⟩, ⟨59, true, (2341/15625)⟩, ⟨57, true, (199887/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 22, [22, 121, 107, 28, 114, 26, 91], ⟨237, true, (88587/500000)⟩⟩, ⟨.polynomial 86, [31, 120, 17, 125, 10, 45, 79], ⟨46, true, (589/4000)⟩⟩, ⟨.polynomial 87, [2, 126, 5, 0, 31, 46, 84], ⟨69, true, (6717/50000)⟩⟩, ⟨.polynomial 88, [113, 0, 18, 125, 112, 122, 43], ⟨389, true, (5429/25000)⟩⟩, ⟨.polynomial 89, [108, 39, 16, 125, 114, 11, 55], ⟨345, true, (169359/1000000)⟩⟩, ⟨.polynomial 90, [115, 6, 20, 40, 1, 126, 80], ⟨78, true, (94811/500000)⟩⟩, ⟨.polynomial 27, [112, 35, 65, 70, 8, 19, 88], ⟨369, true, (118059/1000000)⟩⟩, ⟨.polynomial 30, [30, 121, 109, 133, 128, 123, 90], ⟨17, true, (53257/250000)⟩⟩]
def state17 : List Endpoint := [⟨17, true, (53257/250000)⟩, ⟨369, true, (118059/1000000)⟩, ⟨78, true, (94811/500000)⟩, ⟨345, true, (169359/1000000)⟩, ⟨389, true, (5429/25000)⟩, ⟨69, true, (6717/50000)⟩, ⟨46, true, (589/4000)⟩, ⟨237, true, (88587/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨17, true, (53257/250000)⟩, ⟨369, true, (118059/1000000)⟩, ⟨78, true, (94811/500000)⟩, ⟨345, true, (169359/1000000)⟩, ⟨69, true, (6717/50000)⟩, ⟨46, true, (589/4000)⟩, ⟨237, true, (88587/500000)⟩, ⟨149, true, (105557/1000000)⟩, ⟨139, true, (1751/12500)⟩, ⟨129, true, (108543/1000000)⟩, ⟨579, true, (145333/1000000)⟩, ⟨578, true, (93819/1000000)⟩, ⟨59, true, (2341/15625)⟩, ⟨57, true, (199887/1000000)⟩, ⟨479, true, (93061/1000000)⟩, ⟨248, true, (3633/25000)⟩, ⟨368, true, (70923/500000)⟩, ⟨358, true, (149157/1000000)⟩, ⟨246, true, (28737/200000)⟩, ⟨126, true, (12039/125000)⟩, ⟨356, true, (66419/200000)⟩, ⟨279, true, (85643/250000)⟩, ⟨259, true, (205363/500000)⟩, ⟨14, true, (96171/250000)⟩, ⟨38, true, (160289/500000)⟩, ⟨13, true, (314401/1000000)⟩, ⟨34, true, (436571/1000000)⟩, ⟨27, true, (298867/1000000)⟩, ⟨249, true, (70143/100000)⟩, ⟨124, true, (70143/100000)⟩, ⟨35, true, (712717/1000000)⟩, ⟨367, true, (29219/200000)⟩, ⟨67, true, (112867/1000000)⟩, ⟨37, true, (183413/500000)⟩, ⟨478, true, (117239/1000000)⟩, ⟨467, false, (18943/100000)⟩, ⟨369, false, (154183/500000)⟩, ⟨347, false, (350607/1000000)⟩, ⟨16, true, (128401/1000000)⟩, ⟨379, false, (199297/500000)⟩, ⟨279, false, (545293/1000000)⟩, ⟨127, false, (148109/250000)⟩, ⟨37, false, (520651/1000000)⟩, ⟨27, false, (477219/1000000)⟩, ⟨378, true, (139801/1000000)⟩, ⟨678, true, (136479/1000000)⟩, ⟨467, true, (5079/50000)⟩, ⟨146, true, (94587/250000)⟩, ⟨234, true, (162059/1000000)⟩, ⟨239, true, (1833/6250)⟩, ⟨157, true, (23741/125000)⟩, ⟨237, false, (160961/500000)⟩, ⟨67, false, (248489/1000000)⟩, ⟨589, false, (289176486897/500000000000)⟩, ⟨359, false, (356809/500000)⟩, ⟨349, false, (787056351047/1000000000000)⟩, ⟨134, false, (427912884013/500000000000)⟩, ⟨345, false, (53784332439/125000000000)⟩, ⟨128, false, (19240418647/25000000000)⟩, ⟨259, false, (356809/500000)⟩, ⟨258, false, (304116158583/500000000000)⟩, ⟨249, false, (13032545921/15625000000)⟩, ⟨124, false, (862467927443/1000000000000)⟩, ⟨245, false, (67299825369/125000000000)⟩, ⟨239, false, (253961/500000)⟩, ⟨123, false, (345132999/781250000)⟩, ⟨235, false, (253961/500000)⟩, ⟨234, false, (215445020779/500000000000)⟩, ⟨58, false, (393746358137/500000000000)⟩, ⟨15, false, (117124227357/200000000000)⟩, ⟨14, false, (138063/200000)⟩, ⟨45, false, (303510717279/500000000000)⟩, ⟨38, false, (385473714229/687500000000)⟩, ⟨13, false, (117124227357/200000000000)⟩, ⟨35, false, (848339/1000000)⟩, ⟨28, false, (182051047257/343750000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (887009203/1562500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (142411632181/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (117403143211/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨29, true, (81516268681/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 26, 27, 28, 31, 32, 33, 34, 35, 37, 38, 39, 40, 42, 43, 44, 45, 46, 49, 52, 55, 56, 57, 60, 61, 62, 64, 66, 68, 72, 74, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 107, 108, 110, 111, 112, 113, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 135] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 32, [47, 90, 46, 92, 79, 91, 63], ⟨167, true, (8501/50000)⟩⟩, ⟨.polynomial 91, [45, 101, 3, 95, 25, 90, 43], ⟨268, true, (14513/125000)⟩⟩, ⟨.polynomial 37, [93, 10, 90, 87, 24, 85, 67], ⟨569, true, (235461/1000000)⟩⟩, ⟨.polynomial 92, [81, 101, 99, 23, 15, 86, 39], ⟨15, true, (173389/1000000)⟩⟩, ⟨.polynomial 93, [31, 11, 25, 27, 103, 83, 66], ⟨79, true, (103477/500000)⟩⟩, ⟨.polynomial 94, [35, 39, 22, 102, 29, 87, 73], ⟨347, true, (8079/50000)⟩⟩, ⟨.polynomial 95, [54, 82, 34, 50, 55, 40, 61], ⟨278, true, (187427/1000000)⟩⟩, ⟨.polynomial 96, [36, 83, 14, 0, 16, 41, 68], ⟨178, true, (23437/200000)⟩⟩]
def state18 : List Endpoint := [⟨178, true, (23437/200000)⟩, ⟨278, true, (187427/1000000)⟩, ⟨347, true, (8079/50000)⟩, ⟨79, true, (103477/500000)⟩, ⟨15, true, (173389/1000000)⟩, ⟨569, true, (235461/1000000)⟩, ⟨268, true, (14513/125000)⟩, ⟨167, true, (8501/50000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 97, [34, 84, 94, 3, 32, 22, 47], ⟨48, true, (224993/1000000)⟩⟩, ⟨.polynomial 39, [39, 85, 26, 4, 33, 19, 77], ⟨379, true, (182531/1000000)⟩⟩, ⟨.polynomial 40, [110, 15, 28], ⟨24, true, (76787/200000)⟩⟩, ⟨.polynomial 98, [111, 106, 9], ⟨28, true, (37763/125000)⟩⟩, ⟨.polynomial 99, [54, 109, 49], ⟨34, false, (389129/500000)⟩⟩, ⟨.polynomial 100, [87, 111, 33], ⟨56, false, (105811/250000)⟩⟩, ⟨.polynomial 44, [112, 109, 30], ⟨38, true, (163923/500000)⟩⟩, ⟨.polynomial 45, [113, 19, 16], ⟨39, true, (345399/1000000)⟩⟩]
def state19 : List Endpoint := [⟨39, true, (345399/1000000)⟩, ⟨38, true, (163923/500000)⟩, ⟨56, false, (105811/250000)⟩, ⟨34, false, (389129/500000)⟩, ⟨28, true, (37763/125000)⟩, ⟨24, true, (76787/200000)⟩, ⟨379, true, (182531/1000000)⟩, ⟨48, true, (224993/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 46, [113, 16, 95], ⟨14, true, (99757/250000)⟩⟩, ⟨.polynomial 101, [114, 69, 52], ⟨46, false, (344919/1000000)⟩⟩, ⟨.polynomial 47, [115, 13, 32], ⟨49, true, (78603/200000)⟩⟩, ⟨.polynomial 48, [32, 21, 30], ⟨58, true, (7552/15625)⟩⟩, ⟨.polynomial 49, [26, 110, 104], ⟨235, true, (181587/500000)⟩⟩, ⟨.polynomial 50, [115, 109, 22], ⟨239, true, (304059/1000000)⟩⟩, ⟨.polynomial 102, [40, 83, 110], ⟨469, false, (298699/500000)⟩⟩, ⟨.polynomial 52, [114, 111, 20], ⟨259, true, (421461/1000000)⟩⟩]
def state20 : List Endpoint := [⟨259, true, (421461/1000000)⟩, ⟨469, false, (298699/500000)⟩, ⟨239, true, (304059/1000000)⟩, ⟨235, true, (181587/500000)⟩, ⟨58, true, (7552/15625)⟩, ⟨49, true, (78603/200000)⟩, ⟨46, false, (344919/1000000)⟩, ⟨14, true, (99757/250000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 53, [114, 17, 35], ⟨258, true, (187123/500000)⟩⟩, ⟨.polynomial 54, [44, 114, 24], ⟨127, true, (89833/250000)⟩⟩, ⟨.polynomial 57, [110, 16, 36], ⟨359, true, (6576/15625)⟩⟩, ⟨.polynomial 58, [106, 61, 19], ⟨148, true, (5116/15625)⟩⟩, ⟨.polynomial 103, [62, 42, 104], ⟨489, true, (3033/10000)⟩⟩, ⟨.polynomial 104, [106, 40, 74], ⟨568, true, (161649/500000)⟩⟩, ⟨.polynomial 59, [15, 72], ⟨378, true, (16099/100000)⟩⟩, ⟨.polynomial 61, [10, 94], ⟨234, true, (172037/1000000)⟩⟩]
def state21 : List Endpoint := [⟨234, true, (172037/1000000)⟩, ⟨378, true, (16099/100000)⟩, ⟨568, true, (161649/500000)⟩, ⟨489, true, (3033/10000)⟩, ⟨148, true, (5116/15625)⟩, ⟨359, true, (6576/15625)⟩, ⟨127, true, (89833/250000)⟩, ⟨258, true, (187123/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 64, [35], ⟨135, false, (830641/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [76, 122, 65, 133, 18, 126, 2], ⟨368, true, (9501/62500)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [109, 32, 129, 134, 17, 63, 6], ⟨146, true, (204399/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [110, 33, 130, 135, 16, 63, 6], ⟨469, true, (4911/12500)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [111, 34, 131, 136, 36, 10, 28], ⟨167, true, (90359/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [111, 121, 50, 70, 133, 45, 115], ⟨179, true, (104093/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [111, 121, 76, 136, 29, 124, 10], ⟨468, true, (151189/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 1,9, true⟩, [81, 70, 71, 137, 135, 47, 1], ⟨169, true, (105187/1000000)⟩⟩]
def state22 : List Endpoint := [⟨169, true, (105187/1000000)⟩, ⟨468, true, (151189/1000000)⟩, ⟨179, true, (104093/1000000)⟩, ⟨167, true, (90359/500000)⟩, ⟨469, true, (4911/12500)⟩, ⟨146, true, (204399/500000)⟩, ⟨368, true, (9501/62500)⟩, ⟨135, false, (830641/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨169, true, (105187/1000000)⟩, ⟨468, true, (151189/1000000)⟩, ⟨167, true, (90359/500000)⟩, ⟨469, true, (4911/12500)⟩, ⟨146, true, (204399/500000)⟩, ⟨368, true, (9501/62500)⟩, ⟨135, false, (830641/1000000)⟩, ⟨234, true, (172037/1000000)⟩, ⟨378, true, (16099/100000)⟩, ⟨568, true, (161649/500000)⟩, ⟨489, true, (3033/10000)⟩, ⟨148, true, (5116/15625)⟩, ⟨359, true, (6576/15625)⟩, ⟨127, true, (89833/250000)⟩, ⟨258, true, (187123/500000)⟩, ⟨259, true, (421461/1000000)⟩, ⟨469, false, (298699/500000)⟩, ⟨239, true, (304059/1000000)⟩, ⟨235, true, (181587/500000)⟩, ⟨58, true, (7552/15625)⟩, ⟨46, false, (344919/1000000)⟩, ⟨14, true, (99757/250000)⟩, ⟨39, true, (345399/1000000)⟩, ⟨38, true, (163923/500000)⟩, ⟨56, false, (105811/250000)⟩, ⟨34, false, (389129/500000)⟩, ⟨28, true, (37763/125000)⟩, ⟨24, true, (76787/200000)⟩, ⟨379, true, (182531/1000000)⟩, ⟨178, true, (23437/200000)⟩, ⟨347, true, (8079/50000)⟩, ⟨15, true, (173389/1000000)⟩, ⟨17, true, (53257/250000)⟩, ⟨369, true, (118059/1000000)⟩, ⟨78, true, (94811/500000)⟩, ⟨345, true, (169359/1000000)⟩, ⟨69, true, (6717/50000)⟩, ⟨46, true, (589/4000)⟩, ⟨237, true, (88587/500000)⟩, ⟨149, true, (105557/1000000)⟩, ⟨139, true, (1751/12500)⟩, ⟨129, true, (108543/1000000)⟩, ⟨57, true, (199887/1000000)⟩, ⟨248, true, (3633/25000)⟩, ⟨358, true, (149157/1000000)⟩, ⟨246, true, (28737/200000)⟩, ⟨126, true, (12039/125000)⟩, ⟨356, true, (66419/200000)⟩, ⟨279, true, (85643/250000)⟩, ⟨13, true, (314401/1000000)⟩, ⟨249, true, (70143/100000)⟩, ⟨124, true, (70143/100000)⟩, ⟨35, true, (712717/1000000)⟩, ⟨478, true, (117239/1000000)⟩, ⟨279, false, (545293/1000000)⟩, ⟨127, false, (148109/250000)⟩, ⟨37, false, (520651/1000000)⟩, ⟨157, true, (23741/125000)⟩, ⟨237, false, (160961/500000)⟩, ⟨589, false, (289176486897/500000000000)⟩, ⟨359, false, (356809/500000)⟩, ⟨349, false, (787056351047/1000000000000)⟩, ⟨134, false, (427912884013/500000000000)⟩, ⟨345, false, (53784332439/125000000000)⟩, ⟨128, false, (19240418647/25000000000)⟩, ⟨259, false, (356809/500000)⟩, ⟨258, false, (304116158583/500000000000)⟩, ⟨249, false, (13032545921/15625000000)⟩, ⟨124, false, (862467927443/1000000000000)⟩, ⟨245, false, (67299825369/125000000000)⟩, ⟨239, false, (253961/500000)⟩, ⟨123, false, (345132999/781250000)⟩, ⟨235, false, (253961/500000)⟩, ⟨234, false, (215445020779/500000000000)⟩, ⟨58, false, (393746358137/500000000000)⟩, ⟨15, false, (117124227357/200000000000)⟩, ⟨14, false, (138063/200000)⟩, ⟨45, false, (303510717279/500000000000)⟩, ⟨38, false, (385473714229/687500000000)⟩, ⟨35, false, (848339/1000000)⟩, ⟨28, false, (182051047257/343750000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (887009203/1562500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (142411632181/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (117403143211/250000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 32, 34, 36, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 53, 55, 57, 58, 59, 60, 61, 65, 68, 69, 70, 74, 80, 81, 82, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 134, 135, 136, 137, 138, 140, 141, 142] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [78, 5, 99, 102, 52, 19], ⟨56, true, (12399/62500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [79, 6, 100, 103, 102, 31, 54], ⟨467, true, (21679/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,8, false⟩, [79, 89, 44, 103, 28, 45, 16], ⟨278, true, (204413/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [80, 90, 45, 104, 102, 4, 12], ⟨678, true, (36861/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [80, 88, 36, 105, 31, 55], ⟨247, true, (146221/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [77, 94, 100, 43, 108, 107, 29], ⟨67, false, (234197/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,8, true⟩, [78, 95, 101, 44, 32, 29, 80], ⟨78, false, (95943/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 2,4, true⟩, [79, 96, 102, 45, 14, 76], ⟨247, false, (309739/1000000)⟩⟩]
def state23 : List Endpoint := [⟨247, false, (309739/1000000)⟩, ⟨78, false, (95943/250000)⟩, ⟨67, false, (234197/1000000)⟩, ⟨247, true, (146221/1000000)⟩, ⟨678, true, (36861/250000)⟩, ⟨278, true, (204413/1000000)⟩, ⟨467, true, (21679/200000)⟩, ⟨56, true, (12399/62500)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 5,8, true⟩, [80, 97, 103, 46, 22, 52], ⟨578, true, (47917/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,9, false⟩, [81, 98, 104, 47, 24, 21], ⟨579, true, (38557/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [82, 99, 105, 48, 51, 50, 93], ⟨179, true, (52233/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [82, 99, 57, 109, 59, 39, 0], ⟨679, true, (17161/100000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [82, 45, 105, 110, 116, 61, 112], ⟨16, true, (66769/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [81, 17, 59, 58, 28, 98, 96], ⟨569, true, (124343/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [82, 98, 27, 9, 64, 53], ⟨479, true, (93531/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [82, 18, 108, 60, 66, 56], ⟨126, true, (96907/1000000)⟩⟩]
def state24 : List Endpoint := [⟨126, true, (96907/1000000)⟩, ⟨479, true, (93531/1000000)⟩, ⟨569, true, (124343/500000)⟩, ⟨16, true, (66769/500000)⟩, ⟨679, true, (17161/100000)⟩, ⟨179, true, (52233/500000)⟩, ⟨579, true, (38557/250000)⟩, ⟨578, true, (47917/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [83, 19, 109, 61, 84, 55], ⟨146, false, (119909/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [84, 2, 65, 12, 121, 38, 117], ⟨17, true, (21869/100000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 3,4, true⟩, [84, 9, 15, 113, 91, 81, 109], ⟨347, false, (17529/50000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [74, 21, 113, 3, 26, 111, 49], ⟨346, true, (228827/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,8, true⟩, [75, 22, 114, 4, 63, 31, 73], ⟨468, true, (158799/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,4, false⟩, [75, 9, 114, 115, 16, 71], ⟨246, true, (144567/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 3,9, true⟩, [76, 10, 115, 116, 92, 50], ⟨369, false, (303539/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 4,7, true⟩, [77, 11, 116, 117, 15, 8], ⟨467, false, (37627/200000)⟩⟩]
def state25 : List Endpoint := [⟨467, false, (37627/200000)⟩, ⟨369, false, (303539/1000000)⟩, ⟨246, true, (144567/1000000)⟩, ⟨468, true, (158799/1000000)⟩, ⟨346, true, (228827/1000000)⟩, ⟨347, false, (17529/50000)⟩, ⟨17, true, (21869/100000)⟩, ⟨146, false, (119909/200000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 4,8, true⟩, [84, 14, 52, 113, 115, 110, 34], ⟨478, true, (60203/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,4, false⟩, [41, 13, 10, 23, 3, 75], ⟨247, true, (29981/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [85, 107, 16, 17, 78, 49, 48], ⟨37, true, (196321/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,6, false⟩, [86, 108, 17, 18, 26, 126, 63], ⟨67, true, (29199/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [87, 109, 18, 19, 75, 33, 61], ⟨367, true, (161531/1000000)⟩⟩, ⟨.polynomial 0, [1, 111], ⟨35, true, (358323/500000)⟩⟩, ⟨.polynomial 65, [124, 28], ⟨124, true, (141649/200000)⟩⟩, ⟨.polynomial 66, [125, 29], ⟨249, true, (141649/200000)⟩⟩]
def state26 : List Endpoint := [⟨249, true, (141649/200000)⟩, ⟨124, true, (141649/200000)⟩, ⟨35, true, (358323/500000)⟩, ⟨367, true, (161531/1000000)⟩, ⟨67, true, (29199/250000)⟩, ⟨37, true, (196321/500000)⟩, ⟨247, true, (29981/200000)⟩, ⟨478, true, (60203/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨249, true, (141649/200000)⟩, ⟨124, true, (141649/200000)⟩, ⟨35, true, (358323/500000)⟩, ⟨367, true, (161531/1000000)⟩, ⟨67, true, (29199/250000)⟩, ⟨37, true, (196321/500000)⟩, ⟨247, true, (29981/200000)⟩, ⟨478, true, (60203/500000)⟩, ⟨467, false, (37627/200000)⟩, ⟨369, false, (303539/1000000)⟩, ⟨246, true, (144567/1000000)⟩, ⟨468, true, (158799/1000000)⟩, ⟨346, true, (228827/1000000)⟩, ⟨347, false, (17529/50000)⟩, ⟨17, true, (21869/100000)⟩, ⟨146, false, (119909/200000)⟩, ⟨479, true, (93531/1000000)⟩, ⟨569, true, (124343/500000)⟩, ⟨16, true, (66769/500000)⟩, ⟨679, true, (17161/100000)⟩, ⟨179, true, (52233/500000)⟩, ⟨579, true, (38557/250000)⟩, ⟨578, true, (47917/500000)⟩, ⟨78, false, (95943/250000)⟩, ⟨67, false, (234197/1000000)⟩, ⟨678, true, (36861/250000)⟩, ⟨278, true, (204413/1000000)⟩, ⟨467, true, (21679/200000)⟩, ⟨56, true, (12399/62500)⟩, ⟨169, true, (105187/1000000)⟩, ⟨469, true, (4911/12500)⟩, ⟨146, true, (204399/500000)⟩, ⟨368, true, (9501/62500)⟩, ⟨135, false, (830641/1000000)⟩, ⟨234, true, (172037/1000000)⟩, ⟨378, true, (16099/100000)⟩, ⟨239, true, (304059/1000000)⟩, ⟨235, true, (181587/500000)⟩, ⟨46, false, (344919/1000000)⟩, ⟨34, false, (389129/500000)⟩, ⟨379, true, (182531/1000000)⟩, ⟨178, true, (23437/200000)⟩, ⟨347, true, (8079/50000)⟩, ⟨15, true, (173389/1000000)⟩, ⟨78, true, (94811/500000)⟩, ⟨345, true, (169359/1000000)⟩, ⟨46, true, (589/4000)⟩, ⟨149, true, (105557/1000000)⟩, ⟨129, true, (108543/1000000)⟩, ⟨57, true, (199887/1000000)⟩, ⟨279, false, (545293/1000000)⟩, ⟨127, false, (148109/250000)⟩, ⟨37, false, (520651/1000000)⟩, ⟨157, true, (23741/125000)⟩, ⟨237, false, (160961/500000)⟩, ⟨589, false, (289176486897/500000000000)⟩, ⟨359, false, (356809/500000)⟩, ⟨349, false, (787056351047/1000000000000)⟩, ⟨134, false, (427912884013/500000000000)⟩, ⟨345, false, (53784332439/125000000000)⟩, ⟨128, false, (19240418647/25000000000)⟩, ⟨259, false, (356809/500000)⟩, ⟨258, false, (304116158583/500000000000)⟩, ⟨249, false, (13032545921/15625000000)⟩, ⟨124, false, (862467927443/1000000000000)⟩, ⟨245, false, (67299825369/125000000000)⟩, ⟨239, false, (253961/500000)⟩, ⟨123, false, (345132999/781250000)⟩, ⟨235, false, (253961/500000)⟩, ⟨234, false, (215445020779/500000000000)⟩, ⟨58, false, (393746358137/500000000000)⟩, ⟨15, false, (117124227357/200000000000)⟩, ⟨14, false, (138063/200000)⟩, ⟨45, false, (303510717279/500000000000)⟩, ⟨38, false, (385473714229/687500000000)⟩, ⟨35, false, (848339/1000000)⟩, ⟨28, false, (182051047257/343750000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (887009203/1562500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (142411632181/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (117403143211/250000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 25, 26, 28, 29, 30, 31, 32, 35, 36, 37, 38, 39, 40, 49, 50, 52, 57, 60, 61, 62, 63, 66, 67, 69, 71, 73, 74, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 67, [99, 46, 10], ⟨24, true, (384817/1000000)⟩⟩, ⟨.polynomial 105, [100, 29, 93], ⟨25, true, (6006/15625)⟩⟩, ⟨.polynomial 69, [100, 48, 14], ⟨34, true, (469077/1000000)⟩⟩, ⟨.polynomial 70, [101, 21, 87], ⟨13, true, (159769/500000)⟩⟩, ⟨.polynomial 71, [102, 99, 36], ⟨38, true, (10563/31250)⟩⟩, ⟨.polynomial 72, [102, 19, 85], ⟨14, true, (40469/100000)⟩⟩, ⟨.polynomial 106, [55, 50, 28], ⟨58, true, (485343/1000000)⟩⟩, ⟨.polynomial 107, [70, 17, 96], ⟨469, false, (149129/250000)⟩⟩]
def state27 : List Endpoint := [⟨469, false, (149129/250000)⟩, ⟨58, true, (485343/1000000)⟩, ⟨14, true, (40469/100000)⟩, ⟨38, true, (10563/31250)⟩, ⟨13, true, (159769/500000)⟩, ⟨34, true, (469077/1000000)⟩, ⟨25, true, (6006/15625)⟩, ⟨24, true, (384817/1000000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 4, [100, 97, 25], ⟨259, true, (217343/500000)⟩⟩, ⟨.polynomial 74, [99, 98, 28], ⟨279, true, (35761/100000)⟩⟩, ⟨.polynomial 108, [52, 50, 26], ⟨349, true, (218821/500000)⟩⟩, ⟨.polynomial 75, [96, 14, 89], ⟨356, true, (347531/1000000)⟩⟩, ⟨.polynomial 76, [97, 52, 33], ⟨359, true, (429759/1000000)⟩⟩, ⟨.polynomial 77, [93, 20, 54], ⟨148, true, (330591/1000000)⟩⟩, ⟨.polynomial 78, [21, 30, 91], ⟨489, true, (306937/1000000)⟩⟩, ⟨.polynomial 5, [17, 110, 113, 8, 89], ⟨56, true, (19937/100000)⟩⟩]
def state28 : List Endpoint := [⟨56, true, (19937/100000)⟩, ⟨489, true, (306937/1000000)⟩, ⟨148, true, (330591/1000000)⟩, ⟨359, true, (429759/1000000)⟩, ⟨356, true, (347531/1000000)⟩, ⟨349, true, (218821/500000)⟩, ⟨279, true, (35761/100000)⟩, ⟨259, true, (217343/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 79, [17, 105, 26, 64, 79], ⟨126, true, (48891/500000)⟩⟩, ⟨.polynomial 80, [23, 106, 17, 107, 67], ⟨246, true, (146357/1000000)⟩⟩, ⟨.polynomial 8, [20, 105, 13, 63, 57], ⟨358, true, (79597/500000)⟩⟩, ⟨.polynomial 109, [15, 0, 14, 105, 94], ⟨138, true, (286153/1000000)⟩⟩, ⟨.polynomial 81, [118, 1, 15, 8, 95], ⟨368, true, (155923/1000000)⟩⟩, ⟨.polynomial 13, [55, 6, 21, 108, 78], ⟨248, true, (75389/500000)⟩⟩, ⟨.polynomial 110, [23, 49, 4, 102, 37], ⟨247, true, (603/4000)⟩⟩, ⟨.polynomial 82, [0, 70, 23, 103, 87], ⟨479, true, (4741/50000)⟩⟩]
def state29 : List Endpoint := [⟨479, true, (4741/50000)⟩, ⟨247, true, (603/4000)⟩, ⟨248, true, (75389/500000)⟩, ⟨368, true, (155923/1000000)⟩, ⟨138, true, (286153/1000000)⟩, ⟨358, true, (79597/500000)⟩, ⟨246, true, (146357/1000000)⟩, ⟨126, true, (48891/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 111, [6, 0, 24, 51, 16], ⟨247, true, (75981/500000)⟩⟩, ⟨.polynomial 14, [23, 110, 27, 116, 93], ⟨57, true, (201597/1000000)⟩⟩, ⟨.polynomial 83, [28, 105, 69, 13, 59], ⟨59, true, (33989/200000)⟩⟩, ⟨.polynomial 85, [118, 14, 18, 112, 95], ⟨579, true, (79139/500000)⟩⟩, ⟨.polynomial 16, [128, 75, 124, 29, 100], ⟨129, true, (27409/250000)⟩⟩, ⟨.polynomial 17, [25, 108, 125, 115, 100], ⟨139, true, (4403/31250)⟩⟩, ⟨.polynomial 112, [121, 65, 56, 115, 84], ⟨578, true, (105561/1000000)⟩⟩, ⟨.polynomial 20, [31, 110, 2, 112, 92], ⟨149, true, (106587/1000000)⟩⟩]
def state30 : List Endpoint := [⟨149, true, (106587/1000000)⟩, ⟨578, true, (105561/1000000)⟩, ⟨139, true, (4403/31250)⟩, ⟨129, true, (27409/250000)⟩, ⟨579, true, (79139/500000)⟩, ⟨59, true, (33989/200000)⟩, ⟨57, true, (201597/1000000)⟩, ⟨247, true, (75981/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 22, [69, 129, 117, 31, 123, 29, 105], ⟨237, true, (186463/1000000)⟩⟩, ⟨.polynomial 86, [34, 128, 19, 132, 11, 51, 93], ⟨46, true, (75847/500000)⟩⟩, ⟨.polynomial 87, [2, 133, 5, 0, 34, 52, 98], ⟨69, true, (28087/200000)⟩⟩, ⟨.polynomial 88, [122, 0, 20, 133, 24, 130, 73], ⟨389, true, (1909/8000)⟩⟩, ⟨.polynomial 89, [118, 41, 17, 133, 123, 10, 59], ⟨345, true, (9129/50000)⟩⟩, ⟨.polynomial 113, [23, 42, 17, 134, 124, 51, 95], ⟨78, true, (20653/100000)⟩⟩, ⟨.polynomial 27, [122, 38, 67, 72, 8, 20, 102], ⟨369, true, (121261/1000000)⟩⟩, ⟨.polynomial 114, [74, 30, 116, 76, 3, 130, 101], ⟨379, true, (207071/1000000)⟩⟩]
def state31 : List Endpoint := [⟨379, true, (207071/1000000)⟩, ⟨369, true, (121261/1000000)⟩, ⟨78, true, (20653/100000)⟩, ⟨345, true, (9129/50000)⟩, ⟨389, true, (1909/8000)⟩, ⟨69, true, (28087/200000)⟩, ⟨46, true, (75847/500000)⟩, ⟨237, true, (186463/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨379, true, (207071/1000000)⟩, ⟨369, true, (121261/1000000)⟩, ⟨78, true, (20653/100000)⟩, ⟨345, true, (9129/50000)⟩, ⟨69, true, (28087/200000)⟩, ⟨46, true, (75847/500000)⟩, ⟨237, true, (186463/1000000)⟩, ⟨149, true, (106587/1000000)⟩, ⟨578, true, (105561/1000000)⟩, ⟨139, true, (4403/31250)⟩, ⟨129, true, (27409/250000)⟩, ⟨579, true, (79139/500000)⟩, ⟨59, true, (33989/200000)⟩, ⟨57, true, (201597/1000000)⟩, ⟨247, true, (75981/500000)⟩, ⟨479, true, (4741/50000)⟩, ⟨248, true, (75389/500000)⟩, ⟨368, true, (155923/1000000)⟩, ⟨358, true, (79597/500000)⟩, ⟨246, true, (146357/1000000)⟩, ⟨126, true, (48891/500000)⟩, ⟨56, true, (19937/100000)⟩, ⟨356, true, (347531/1000000)⟩, ⟨279, true, (35761/100000)⟩, ⟨259, true, (217343/500000)⟩, ⟨14, true, (40469/100000)⟩, ⟨38, true, (10563/31250)⟩, ⟨13, true, (159769/500000)⟩, ⟨24, true, (384817/1000000)⟩, ⟨249, true, (141649/200000)⟩, ⟨124, true, (141649/200000)⟩, ⟨35, true, (358323/500000)⟩, ⟨367, true, (161531/1000000)⟩, ⟨67, true, (29199/250000)⟩, ⟨478, true, (60203/500000)⟩, ⟨467, false, (37627/200000)⟩, ⟨369, false, (303539/1000000)⟩, ⟨468, true, (158799/1000000)⟩, ⟨347, false, (17529/50000)⟩, ⟨17, true, (21869/100000)⟩, ⟨179, true, (52233/500000)⟩, ⟨67, false, (234197/1000000)⟩, ⟨678, true, (36861/250000)⟩, ⟨467, true, (21679/200000)⟩, ⟨469, true, (4911/12500)⟩, ⟨146, true, (204399/500000)⟩, ⟨234, true, (172037/1000000)⟩, ⟨378, true, (16099/100000)⟩, ⟨239, true, (304059/1000000)⟩, ⟨279, false, (545293/1000000)⟩, ⟨127, false, (148109/250000)⟩, ⟨37, false, (520651/1000000)⟩, ⟨157, true, (23741/125000)⟩, ⟨237, false, (160961/500000)⟩, ⟨589, false, (289176486897/500000000000)⟩, ⟨359, false, (356809/500000)⟩, ⟨349, false, (787056351047/1000000000000)⟩, ⟨345, false, (53784332439/125000000000)⟩, ⟨128, false, (19240418647/25000000000)⟩, ⟨259, false, (356809/500000)⟩, ⟨258, false, (304116158583/500000000000)⟩, ⟨249, false, (13032545921/15625000000)⟩, ⟨124, false, (862467927443/1000000000000)⟩, ⟨245, false, (67299825369/125000000000)⟩, ⟨239, false, (253961/500000)⟩, ⟨123, false, (345132999/781250000)⟩, ⟨235, false, (253961/500000)⟩, ⟨234, false, (215445020779/500000000000)⟩, ⟨58, false, (393746358137/500000000000)⟩, ⟨15, false, (117124227357/200000000000)⟩, ⟨14, false, (138063/200000)⟩, ⟨45, false, (303510717279/500000000000)⟩, ⟨38, false, (385473714229/687500000000)⟩, ⟨35, false, (848339/1000000)⟩, ⟨28, false, (182051047257/343750000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (887009203/1562500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (142411632181/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (117403143211/250000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 21, 22, 23, 24, 28, 30, 31, 34, 35, 36, 39, 40, 41, 42, 43, 44, 47, 48, 49, 51, 53, 54, 60, 64, 65, 67, 70, 71, 74, 75, 76, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 32, [45, 89, 43, 91, 78, 90, 63], ⟨167, true, (22653/125000)⟩⟩, ⟨.polynomial 115, [44, 25, 16, 91, 45, 90, 64], ⟨679, true, (171757/1000000)⟩⟩, ⟨.polynomial 91, [49, 99, 4, 94, 28, 90, 53], ⟨268, true, (15753/125000)⟩⟩, ⟨.polynomial 92, [80, 99, 97, 25, 15, 85, 39], ⟨15, true, (187041/1000000)⟩⟩, ⟨.polynomial 94, [35, 38, 22, 99, 30, 85, 72], ⟨347, true, (42073/250000)⟩⟩, ⟨.polynomial 95, [51, 80, 34, 52, 53, 39, 61], ⟨278, true, (211713/1000000)⟩⟩, ⟨.polynomial 96, [36, 81, 13, 0, 16, 40, 67], ⟨178, true, (2437/20000)⟩⟩, ⟨.polynomial 116, [35, 47, 32, 30, 105, 22, 69], ⟨79, true, (112317/500000)⟩⟩]
def state32 : List Endpoint := [⟨79, true, (112317/500000)⟩, ⟨178, true, (2437/20000)⟩, ⟨278, true, (211713/1000000)⟩, ⟨347, true, (42073/250000)⟩, ⟨15, true, (187041/1000000)⟩, ⟨268, true, (15753/125000)⟩, ⟨679, true, (171757/1000000)⟩, ⟨167, true, (22653/125000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 117, [105, 29, 98], ⟨25, true, (38537/100000)⟩⟩, ⟨.polynomial 98, [106, 102, 6], ⟨28, true, (39003/125000)⟩⟩, ⟨.polynomial 99, [61, 105, 48], ⟨34, false, (778231/1000000)⟩⟩, ⟨.polynomial 100, [84, 107, 33], ⟨56, false, (6372/15625)⟩⟩, ⟨.polynomial 44, [108, 105, 29], ⟨38, true, (341923/1000000)⟩⟩, ⟨.polynomial 45, [109, 17, 14], ⟨39, true, (44337/125000)⟩⟩, ⟨.polynomial 101, [109, 55, 49], ⟨46, false, (82333/250000)⟩⟩, ⟨.polynomial 47, [110, 7, 30], ⟨49, true, (206227/500000)⟩⟩]
def state33 : List Endpoint := [⟨49, true, (206227/500000)⟩, ⟨46, false, (82333/250000)⟩, ⟨39, true, (44337/125000)⟩, ⟨38, true, (341923/1000000)⟩, ⟨56, false, (6372/15625)⟩, ⟨34, false, (778231/1000000)⟩, ⟨28, true, (39003/125000)⟩, ⟨25, true, (38537/100000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 48, [29, 18, 24], ⟨58, true, (64211/125000)⟩⟩, ⟨.polynomial 49, [23, 106, 100], ⟨235, true, (372463/1000000)⟩⟩, ⟨.polynomial 118, [110, 38, 100], ⟨123, true, (141891/500000)⟩⟩, ⟨.polynomial 50, [111, 106, 20], ⟨239, true, (307261/1000000)⟩⟩, ⟨.polynomial 51, [34, 109, 101], ⟨245, true, (168981/500000)⟩⟩, ⟨.polynomial 102, [40, 82, 108], ⟨469, false, (297363/500000)⟩⟩, ⟨.polynomial 53, [111, 16, 30], ⟨258, true, (205137/500000)⟩⟩, ⟨.polynomial 54, [43, 111, 22], ⟨127, true, (186003/500000)⟩⟩]
def state34 : List Endpoint := [⟨127, true, (186003/500000)⟩, ⟨258, true, (205137/500000)⟩, ⟨469, false, (297363/500000)⟩, ⟨245, true, (168981/500000)⟩, ⟨239, true, (307261/1000000)⟩, ⟨123, true, (141891/500000)⟩, ⟨235, true, (372463/1000000)⟩, ⟨58, true, (64211/125000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 55, [112, 111, 22], ⟨279, true, (357757/1000000)⟩⟩, ⟨.polynomial 57, [108, 25, 36], ⟨359, true, (458349/1000000)⟩⟩, ⟨.polynomial 58, [104, 60, 19], ⟨148, true, (41907/125000)⟩⟩, ⟨.polynomial 103, [61, 42, 102], ⟨489, true, (154113/500000)⟩⟩, ⟨.polynomial 119, [80, 36, 21], ⟨158, true, (417339/1000000)⟩⟩, ⟨.polynomial 104, [105, 37, 71], ⟨568, true, (69201/200000)⟩⟩, ⟨.polynomial 59, [17, 81], ⟨378, true, (83951/500000)⟩⟩, ⟨.polynomial 61, [13, 94], ⟨234, true, (88219/500000)⟩⟩]
def state35 : List Endpoint := [⟨234, true, (88219/500000)⟩, ⟨378, true, (83951/500000)⟩, ⟨568, true, (69201/200000)⟩, ⟨158, true, (417339/1000000)⟩, ⟨489, true, (154113/500000)⟩, ⟨148, true, (41907/125000)⟩, ⟨359, true, (458349/1000000)⟩, ⟨279, true, (357757/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 64, [35], ⟨135, false, (40871/50000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [107, 30, 126, 130, 58, 63, 6], ⟨146, true, (104319/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [108, 31, 127, 131, 18, 63, 6], ⟨469, true, (50409/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [109, 32, 128, 132, 74, 11, 28], ⟨167, true, (94411/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,8, false⟩, [109, 58, 57, 132, 23, 54], ⟨368, true, (39381/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 1,9, true⟩, [88, 69, 70, 133, 131, 46, 77], ⟨169, true, (1653/15625)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [110, 1, 131, 134, 69, 21], ⟨56, true, (25509/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [111, 2, 132, 135, 134, 34, 73], ⟨467, true, (55017/500000)⟩⟩]
def state36 : List Endpoint := [⟨467, true, (55017/500000)⟩, ⟨56, true, (25509/125000)⟩, ⟨169, true, (1653/15625)⟩, ⟨368, true, (39381/250000)⟩, ⟨167, true, (94411/500000)⟩, ⟨469, true, (50409/125000)⟩, ⟨146, true, (104319/250000)⟩, ⟨135, false, (40871/50000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨467, true, (55017/500000)⟩, ⟨56, true, (25509/125000)⟩, ⟨169, true, (1653/15625)⟩, ⟨368, true, (39381/250000)⟩, ⟨167, true, (94411/500000)⟩, ⟨469, true, (50409/125000)⟩, ⟨146, true, (104319/250000)⟩, ⟨135, false, (40871/50000)⟩, ⟨234, true, (88219/500000)⟩, ⟨378, true, (83951/500000)⟩, ⟨568, true, (69201/200000)⟩, ⟨158, true, (417339/1000000)⟩, ⟨489, true, (154113/500000)⟩, ⟨148, true, (41907/125000)⟩, ⟨359, true, (458349/1000000)⟩, ⟨279, true, (357757/1000000)⟩, ⟨127, true, (186003/500000)⟩, ⟨258, true, (205137/500000)⟩, ⟨469, false, (297363/500000)⟩, ⟨245, true, (168981/500000)⟩, ⟨239, true, (307261/1000000)⟩, ⟨123, true, (141891/500000)⟩, ⟨235, true, (372463/1000000)⟩, ⟨46, false, (82333/250000)⟩, ⟨39, true, (44337/125000)⟩, ⟨38, true, (341923/1000000)⟩, ⟨56, false, (6372/15625)⟩, ⟨34, false, (778231/1000000)⟩, ⟨28, true, (39003/125000)⟩, ⟨25, true, (38537/100000)⟩, ⟨79, true, (112317/500000)⟩, ⟨178, true, (2437/20000)⟩, ⟨347, true, (42073/250000)⟩, ⟨15, true, (187041/1000000)⟩, ⟨379, true, (207071/1000000)⟩, ⟨369, true, (121261/1000000)⟩, ⟨78, true, (20653/100000)⟩, ⟨345, true, (9129/50000)⟩, ⟨69, true, (28087/200000)⟩, ⟨46, true, (75847/500000)⟩, ⟨237, true, (186463/1000000)⟩, ⟨149, true, (106587/1000000)⟩, ⟨578, true, (105561/1000000)⟩, ⟨139, true, (4403/31250)⟩, ⟨129, true, (27409/250000)⟩, ⟨57, true, (201597/1000000)⟩, ⟨247, true, (75981/500000)⟩, ⟨248, true, (75389/500000)⟩, ⟨246, true, (146357/1000000)⟩, ⟨126, true, (48891/500000)⟩, ⟨356, true, (347531/1000000)⟩, ⟨259, true, (217343/500000)⟩, ⟨14, true, (40469/100000)⟩, ⟨13, true, (159769/500000)⟩, ⟨249, true, (141649/200000)⟩, ⟨124, true, (141649/200000)⟩, ⟨35, true, (358323/500000)⟩, ⟨478, true, (60203/500000)⟩, ⟨468, true, (158799/1000000)⟩, ⟨279, false, (545293/1000000)⟩, ⟨127, false, (148109/250000)⟩, ⟨37, false, (520651/1000000)⟩, ⟨237, false, (160961/500000)⟩, ⟨589, false, (289176486897/500000000000)⟩, ⟨359, false, (356809/500000)⟩, ⟨349, false, (787056351047/1000000000000)⟩, ⟨345, false, (53784332439/125000000000)⟩, ⟨128, false, (19240418647/25000000000)⟩, ⟨259, false, (356809/500000)⟩, ⟨258, false, (304116158583/500000000000)⟩, ⟨249, false, (13032545921/15625000000)⟩, ⟨124, false, (862467927443/1000000000000)⟩, ⟨245, false, (67299825369/125000000000)⟩, ⟨239, false, (253961/500000)⟩, ⟨123, false, (345132999/781250000)⟩, ⟨235, false, (253961/500000)⟩, ⟨234, false, (215445020779/500000000000)⟩, ⟨58, false, (393746358137/500000000000)⟩, ⟨15, false, (117124227357/200000000000)⟩, ⟨14, false, (138063/200000)⟩, ⟨45, false, (303510717279/500000000000)⟩, ⟨38, false, (385473714229/687500000000)⟩, ⟨35, false, (848339/1000000)⟩, ⟨28, false, (182051047257/343750000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (887009203/1562500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (142411632181/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 25, 26, 27, 28, 29, 30, 31, 32, 33, 35, 36, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 53, 54, 56, 59, 60, 62, 64, 65, 67, 69, 70, 71, 74, 77, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 132, 133, 134, 135, 136, 137, 138, 139] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [81, 3, 101, 104, 33, 93, 11], ⟨156, true, (36047/125000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,8, false⟩, [81, 91, 46, 104, 29, 48, 18], ⟨278, true, (107619/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [82, 92, 47, 105, 103, 60, 12], ⟨678, true, (76807/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,5, true⟩, [78, 95, 101, 43, 32, 59], ⟨57, true, (100889/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [79, 96, 102, 44, 109, 108, 30], ⟨67, false, (112207/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,8, true⟩, [80, 97, 103, 45, 33, 30, 82], ⟨78, false, (189689/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 2,4, true⟩, [81, 98, 104, 46, 14, 78], ⟨247, false, (308933/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 3,1, false⟩, [82, 99, 105, 47, 28, 14], ⟨137, false, (466123/1000000)⟩⟩]
def state37 : List Endpoint := [⟨137, false, (466123/1000000)⟩, ⟨247, false, (308933/1000000)⟩, ⟨78, false, (189689/500000)⟩, ⟨67, false, (112207/500000)⟩, ⟨57, true, (100889/500000)⟩, ⟨678, true, (76807/500000)⟩, ⟨278, true, (107619/500000)⟩, ⟨156, true, (36047/125000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 4,5, false⟩, [83, 100, 106, 48, 27, 45], ⟨457, true, (9531/100000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,9, false⟩, [84, 101, 107, 49, 60, 23], ⟨579, true, (163513/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [85, 102, 108, 50, 54, 53, 96], ⟨179, true, (20963/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [85, 102, 60, 111, 26, 45, 0], ⟨679, true, (22587/125000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [85, 47, 108, 112, 118, 65, 114], ⟨16, true, (67239/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [84, 19, 62, 61, 64, 101, 99], ⟨569, true, (258313/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [85, 101, 30, 60, 68, 55], ⟨479, true, (1903/20000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [85, 20, 111, 63, 70, 59], ⟨126, true, (49103/500000)⟩⟩]
def state38 : List Endpoint := [⟨126, true, (49103/500000)⟩, ⟨479, true, (1903/20000)⟩, ⟨569, true, (258313/1000000)⟩, ⟨16, true, (67239/500000)⟩, ⟨679, true, (22587/125000)⟩, ⟨179, true, (20963/200000)⟩, ⟨579, true, (163513/1000000)⟩, ⟨457, true, (9531/100000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [86, 1, 31, 62, 122, 68, 118], ⟨17, true, (22669/100000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 3,4, true⟩, [86, 59, 15, 115, 93, 83, 111], ⟨347, false, (350569/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [78, 22, 115, 2, 26, 113, 50], ⟨346, true, (58473/250000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,8, true⟩, [79, 23, 116, 3, 66, 32, 76], ⟨468, true, (163813/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,4, false⟩, [79, 8, 116, 117, 66, 74], ⟨246, true, (36677/250000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 3,9, true⟩, [80, 9, 117, 118, 94, 55], ⟨369, false, (149677/500000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 4,7, true⟩, [81, 10, 118, 119, 15, 7], ⟨467, false, (2927/15625)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 4,8, true⟩, [87, 13, 57, 115, 117, 112, 35], ⟨478, true, (15131/125000)⟩⟩]
def state39 : List Endpoint := [⟨478, true, (15131/125000)⟩, ⟨467, false, (2927/15625)⟩, ⟨369, false, (149677/500000)⟩, ⟨246, true, (36677/250000)⟩, ⟨468, true, (163813/1000000)⟩, ⟨346, true, (58473/250000)⟩, ⟨347, false, (350569/1000000)⟩, ⟨17, true, (22669/100000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 2,4, false⟩, [42, 12, 9, 24, 3, 78], ⟨247, true, (38627/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [88, 109, 15, 67, 81, 50, 49], ⟨37, true, (40451/100000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,6, false⟩, [89, 110, 16, 68, 27, 127, 64], ⟨67, true, (59759/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [90, 111, 17, 69, 77, 30, 62], ⟨367, true, (167897/1000000)⟩⟩, ⟨.polynomial 0, [1, 113], ⟨35, true, (89921/125000)⟩⟩, ⟨.polynomial 65, [126, 29], ⟨124, true, (177471/250000)⟩⟩, ⟨.polynomial 66, [127, 30], ⟨249, true, (177471/250000)⟩⟩, ⟨.polynomial 67, [136, 70, 10], ⟨24, true, (195701/500000)⟩⟩]
def state40 : List Endpoint := [⟨24, true, (195701/500000)⟩, ⟨249, true, (177471/250000)⟩, ⟨124, true, (177471/250000)⟩, ⟨35, true, (89921/125000)⟩, ⟨367, true, (167897/1000000)⟩, ⟨67, true, (59759/500000)⟩, ⟨37, true, (40451/100000)⟩, ⟨247, true, (38627/250000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨24, true, (195701/500000)⟩, ⟨249, true, (177471/250000)⟩, ⟨124, true, (177471/250000)⟩, ⟨35, true, (89921/125000)⟩, ⟨367, true, (167897/1000000)⟩, ⟨67, true, (59759/500000)⟩, ⟨37, true, (40451/100000)⟩, ⟨247, true, (38627/250000)⟩, ⟨478, true, (15131/125000)⟩, ⟨467, false, (2927/15625)⟩, ⟨369, false, (149677/500000)⟩, ⟨246, true, (36677/250000)⟩, ⟨468, true, (163813/1000000)⟩, ⟨346, true, (58473/250000)⟩, ⟨347, false, (350569/1000000)⟩, ⟨17, true, (22669/100000)⟩, ⟨126, true, (49103/500000)⟩, ⟨479, true, (1903/20000)⟩, ⟨569, true, (258313/1000000)⟩, ⟨16, true, (67239/500000)⟩, ⟨679, true, (22587/125000)⟩, ⟨179, true, (20963/200000)⟩, ⟨579, true, (163513/1000000)⟩, ⟨457, true, (9531/100000)⟩, ⟨137, false, (466123/1000000)⟩, ⟨78, false, (189689/500000)⟩, ⟨67, false, (112207/500000)⟩, ⟨57, true, (100889/500000)⟩, ⟨678, true, (76807/500000)⟩, ⟨278, true, (107619/500000)⟩, ⟨156, true, (36047/125000)⟩, ⟨467, true, (55017/500000)⟩, ⟨169, true, (1653/15625)⟩, ⟨368, true, (39381/250000)⟩, ⟨167, true, (94411/500000)⟩, ⟨135, false, (40871/50000)⟩, ⟨234, true, (88219/500000)⟩, ⟨378, true, (83951/500000)⟩, ⟨239, true, (307261/1000000)⟩, ⟨235, true, (372463/1000000)⟩, ⟨46, false, (82333/250000)⟩, ⟨34, false, (778231/1000000)⟩, ⟨79, true, (112317/500000)⟩, ⟨178, true, (2437/20000)⟩, ⟨347, true, (42073/250000)⟩, ⟨15, true, (187041/1000000)⟩, ⟨379, true, (207071/1000000)⟩, ⟨78, true, (20653/100000)⟩, ⟨345, true, (9129/50000)⟩, ⟨46, true, (75847/500000)⟩, ⟨149, true, (106587/1000000)⟩, ⟨578, true, (105561/1000000)⟩, ⟨129, true, (27409/250000)⟩, ⟨279, false, (545293/1000000)⟩, ⟨127, false, (148109/250000)⟩, ⟨37, false, (520651/1000000)⟩, ⟨237, false, (160961/500000)⟩, ⟨589, false, (289176486897/500000000000)⟩, ⟨359, false, (356809/500000)⟩, ⟨349, false, (787056351047/1000000000000)⟩, ⟨345, false, (53784332439/125000000000)⟩, ⟨128, false, (19240418647/25000000000)⟩, ⟨259, false, (356809/500000)⟩, ⟨258, false, (304116158583/500000000000)⟩, ⟨249, false, (13032545921/15625000000)⟩, ⟨124, false, (862467927443/1000000000000)⟩, ⟨245, false, (67299825369/125000000000)⟩, ⟨239, false, (253961/500000)⟩, ⟨123, false, (345132999/781250000)⟩, ⟨235, false, (253961/500000)⟩, ⟨234, false, (215445020779/500000000000)⟩, ⟨58, false, (393746358137/500000000000)⟩, ⟨15, false, (117124227357/200000000000)⟩, ⟨14, false, (138063/200000)⟩, ⟨45, false, (303510717279/500000000000)⟩, ⟨38, false, (385473714229/687500000000)⟩, ⟨35, false, (848339/1000000)⟩, ⟨28, false, (182051047257/343750000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (887009203/1562500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (142411632181/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 39, 40, 41, 52, 54, 55, 59, 62, 63, 64, 65, 66, 68, 69, 71, 73, 74, 76, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.polynomial 68, [98, 5, 90], ⟨27, true, (152759/500000)⟩⟩, ⟨.polynomial 69, [98, 50, 14], ⟨34, true, (239293/500000)⟩⟩, ⟨.polynomial 70, [99, 21, 86], ⟨13, true, (160239/500000)⟩⟩, ⟨.polynomial 71, [100, 97, 36], ⟨38, true, (85881/250000)⟩⟩, ⟨.polynomial 72, [100, 19, 85], ⟨14, true, (41269/100000)⟩⟩, ⟨.polynomial 106, [32, 52, 56], ⟨58, true, (513869/1000000)⟩⟩, ⟨.polynomial 3, [13, 97, 29], ⟨245, true, (171409/500000)⟩⟩, ⟨.polynomial 107, [71, 18, 96], ⟨469, false, (951/1600)⟩⟩]
def state41 : List Endpoint := [⟨469, false, (951/1600)⟩, ⟨245, true, (171409/500000)⟩, ⟨58, true, (513869/1000000)⟩, ⟨14, true, (41269/100000)⟩, ⟨38, true, (85881/250000)⟩, ⟨13, true, (160239/500000)⟩, ⟨34, true, (239293/500000)⟩, ⟨27, true, (152759/500000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 120, [100, 24, 38], ⟨125, true, (239791/500000)⟩⟩, ⟨.polynomial 4, [101, 98, 27], ⟨259, true, (444313/1000000)⟩⟩, ⟨.polynomial 74, [100, 99, 30], ⟨279, true, (45837/125000)⟩⟩, ⟨.polynomial 108, [55, 57, 28], ⟨349, true, (470513/1000000)⟩⟩, ⟨.polynomial 75, [97, 16, 91], ⟨356, true, (353897/1000000)⟩⟩, ⟨.polynomial 76, [98, 59, 35], ⟨359, true, (14487/31250)⟩⟩, ⟨.polynomial 77, [95, 22, 57], ⟨148, true, (167949/500000)⟩⟩, ⟨.polynomial 78, [23, 32, 93], ⟨489, true, (154599/500000)⟩⟩]
def state42 : List Endpoint := [⟨489, true, (154599/500000)⟩, ⟨148, true, (167949/500000)⟩, ⟨359, true, (14487/31250)⟩, ⟨356, true, (353897/1000000)⟩, ⟨349, true, (470513/1000000)⟩, ⟨279, true, (45837/125000)⟩, ⟨259, true, (444313/1000000)⟩, ⟨125, true, (239791/500000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 5, [19, 110, 113, 10, 91], ⟨56, true, (204553/1000000)⟩⟩, ⟨.polynomial 79, [19, 106, 28, 69, 81], ⟨126, true, (19687/200000)⟩⟩, ⟨.polynomial 80, [25, 107, 19, 108, 71], ⟨246, true, (73711/500000)⟩⟩, ⟨.polynomial 8, [22, 106, 15, 67, 60], ⟨358, true, (166559/1000000)⟩⟩, ⟨.polynomial 81, [117, 0, 16, 7, 96], ⟨368, true, (32313/200000)⟩⟩, ⟨.polynomial 13, [57, 5, 22, 108, 80], ⟨248, true, (30639/200000)⟩⟩, ⟨.polynomial 82, [29, 72, 23, 103, 87], ⟨479, true, (95641/1000000)⟩⟩, ⟨.polynomial 111, [4, 0, 24, 54, 15], ⟨247, true, (155139/1000000)⟩⟩]
def state43 : List Endpoint := [⟨247, true, (155139/1000000)⟩, ⟨479, true, (95641/1000000)⟩, ⟨248, true, (30639/200000)⟩, ⟨368, true, (32313/200000)⟩, ⟨358, true, (166559/1000000)⟩, ⟨246, true, (73711/500000)⟩, ⟨126, true, (19687/200000)⟩, ⟨56, true, (204553/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 83, [27, 104, 69, 10, 59], ⟨59, true, (187921/1000000)⟩⟩, ⟨.polynomial 121, [18, 110, 116, 73, 94], ⟨457, true, (96199/1000000)⟩⟩, ⟨.polynomial 15, [17, 111, 117, 112, 95], ⟨157, true, (191753/1000000)⟩⟩, ⟨.polynomial 85, [118, 13, 17, 112, 96], ⟨579, true, (33247/200000)⟩⟩, ⟨.polynomial 16, [127, 78, 123, 30, 101], ⟨129, true, (21999/200000)⟩⟩, ⟨.polynomial 17, [26, 109, 124, 115, 101], ⟨139, true, (28209/200000)⟩⟩, ⟨.polynomial 122, [29, 115, 36, 121, 86], ⟨57, true, (205119/1000000)⟩⟩, ⟨.polynomial 112, [122, 68, 60, 116, 87], ⟨578, true, (22137/200000)⟩⟩]
def state44 : List Endpoint := [⟨578, true, (22137/200000)⟩, ⟨57, true, (205119/1000000)⟩, ⟨139, true, (28209/200000)⟩, ⟨129, true, (21999/200000)⟩, ⟨579, true, (33247/200000)⟩, ⟨157, true, (191753/1000000)⟩, ⟨457, true, (96199/1000000)⟩, ⟨59, true, (187921/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨578, true, (22137/200000)⟩, ⟨57, true, (205119/1000000)⟩, ⟨139, true, (28209/200000)⟩, ⟨129, true, (21999/200000)⟩, ⟨579, true, (33247/200000)⟩, ⟨157, true, (191753/1000000)⟩, ⟨457, true, (96199/1000000)⟩, ⟨59, true, (187921/1000000)⟩, ⟨247, true, (155139/1000000)⟩, ⟨479, true, (95641/1000000)⟩, ⟨248, true, (30639/200000)⟩, ⟨368, true, (32313/200000)⟩, ⟨358, true, (166559/1000000)⟩, ⟨246, true, (73711/500000)⟩, ⟨126, true, (19687/200000)⟩, ⟨56, true, (204553/1000000)⟩, ⟨489, true, (154599/500000)⟩, ⟨148, true, (167949/500000)⟩, ⟨356, true, (353897/1000000)⟩, ⟨349, true, (470513/1000000)⟩, ⟨279, true, (45837/125000)⟩, ⟨259, true, (444313/1000000)⟩, ⟨14, true, (41269/100000)⟩, ⟨38, true, (85881/250000)⟩, ⟨13, true, (160239/500000)⟩, ⟨34, true, (239293/500000)⟩, ⟨24, true, (195701/500000)⟩, ⟨249, true, (177471/250000)⟩, ⟨124, true, (177471/250000)⟩, ⟨35, true, (89921/125000)⟩, ⟨367, true, (167897/1000000)⟩, ⟨67, true, (59759/500000)⟩, ⟨37, true, (40451/100000)⟩, ⟨478, true, (15131/125000)⟩, ⟨467, false, (2927/15625)⟩, ⟨369, false, (149677/500000)⟩, ⟨468, true, (163813/1000000)⟩, ⟨347, false, (350569/1000000)⟩, ⟨17, true, (22669/100000)⟩, ⟨16, true, (67239/500000)⟩, ⟨179, true, (20963/200000)⟩, ⟨137, false, (466123/1000000)⟩, ⟨78, false, (189689/500000)⟩, ⟨67, false, (112207/500000)⟩, ⟨678, true, (76807/500000)⟩, ⟨169, true, (1653/15625)⟩, ⟨167, true, (94411/500000)⟩, ⟨234, true, (88219/500000)⟩, ⟨378, true, (83951/500000)⟩, ⟨239, true, (307261/1000000)⟩, ⟨235, true, (372463/1000000)⟩, ⟨46, false, (82333/250000)⟩, ⟨79, true, (112317/500000)⟩, ⟨279, false, (545293/1000000)⟩, ⟨127, false, (148109/250000)⟩, ⟨37, false, (520651/1000000)⟩, ⟨237, false, (160961/500000)⟩, ⟨589, false, (289176486897/500000000000)⟩, ⟨359, false, (356809/500000)⟩, ⟨349, false, (787056351047/1000000000000)⟩, ⟨345, false, (53784332439/125000000000)⟩, ⟨128, false, (19240418647/25000000000)⟩, ⟨259, false, (356809/500000)⟩, ⟨258, false, (304116158583/500000000000)⟩, ⟨249, false, (13032545921/15625000000)⟩, ⟨124, false, (862467927443/1000000000000)⟩, ⟨245, false, (67299825369/125000000000)⟩, ⟨239, false, (253961/500000)⟩, ⟨123, false, (345132999/781250000)⟩, ⟨235, false, (253961/500000)⟩, ⟨234, false, (215445020779/500000000000)⟩, ⟨58, false, (393746358137/500000000000)⟩, ⟨15, false, (117124227357/200000000000)⟩, ⟨14, false, (138063/200000)⟩, ⟨45, false, (303510717279/500000000000)⟩, ⟨38, false, (385473714229/687500000000)⟩, ⟨35, false, (848339/1000000)⟩, ⟨28, false, (182051047257/343750000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (887009203/1562500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (142411632181/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 27, 28, 29, 30, 32, 33, 34, 35, 36, 37, 38, 40, 41, 42, 44, 46, 47, 51, 53, 56, 57, 58, 60, 64, 66, 68, 69, 70, 71, 72, 74, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 20, [27, 80, 3, 82, 62], ⟨149, true, (3339/31250)⟩⟩, ⟨.polynomial 22, [51, 97, 86, 27, 92, 26, 75], ⟨237, true, (11897/62500)⟩⟩, ⟨.polynomial 86, [30, 96, 19, 100, 12, 41, 63], ⟨46, true, (153139/1000000)⟩⟩, ⟨.polynomial 87, [2, 101, 6, 0, 30, 42, 68], ⟨69, true, (70869/500000)⟩⟩, ⟨.polynomial 88, [91, 0, 20, 101, 23, 98, 55], ⟨389, true, (260207/1000000)⟩⟩, ⟨.polynomial 89, [88, 37, 17, 101, 92, 6, 47], ⟨345, true, (190273/1000000)⟩⟩, ⟨.polynomial 90, [93, 58, 22, 38, 1, 102, 65], ⟨78, true, (108101/500000)⟩⟩, ⟨.polynomial 27, [91, 34, 52, 54, 9, 20, 72], ⟨369, true, (122297/1000000)⟩⟩]
def state45 : List Endpoint := [⟨369, true, (122297/1000000)⟩, ⟨78, true, (108101/500000)⟩, ⟨345, true, (190273/1000000)⟩, ⟨389, true, (260207/1000000)⟩, ⟨69, true, (70869/500000)⟩, ⟨46, true, (153139/1000000)⟩, ⟨237, true, (11897/62500)⟩, ⟨149, true, (3339/31250)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 114, [56, 29, 86, 58, 3, 99, 71], ⟨379, true, (54847/250000)⟩⟩, ⟨.polynomial 91, [57, 107, 2, 102, 32, 99, 64], ⟨268, true, (12997/100000)⟩⟩, ⟨.polynomial 92, [90, 107, 105, 28, 17, 94, 45], ⟨15, true, (98609/500000)⟩⟩, ⟨.polynomial 123, [0, 2, 91, 43, 106, 96, 52], ⟨59, true, (38417/200000)⟩⟩, ⟨.polynomial 94, [41, 45, 24, 108, 35, 18, 83], ⟨347, true, (17221/100000)⟩⟩, ⟨.polynomial 95, [60, 91, 40, 61, 62, 46, 72], ⟨278, true, (219543/1000000)⟩⟩, ⟨.polynomial 96, [42, 92, 13, 0, 17, 47, 78], ⟨178, true, (123239/1000000)⟩⟩, ⟨.polynomial 116, [41, 55, 37, 35, 114, 24, 80], ⟨79, true, (233343/1000000)⟩⟩]
def state46 : List Endpoint := [⟨79, true, (233343/1000000)⟩, ⟨178, true, (123239/1000000)⟩, ⟨278, true, (219543/1000000)⟩, ⟨347, true, (17221/100000)⟩, ⟨59, true, (38417/200000)⟩, ⟨15, true, (98609/500000)⟩, ⟨268, true, (12997/100000)⟩, ⟨379, true, (54847/250000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 98, [114, 110, 6], ⟨28, true, (31597/100000)⟩⟩, ⟨.polynomial 99, [72, 113, 54], ⟨34, false, (38911/50000)⟩⟩, ⟨.polynomial 100, [94, 115, 36], ⟨56, false, (200721/500000)⟩⟩, ⟨.polynomial 44, [116, 113, 30], ⟨38, true, (69513/200000)⟩⟩, ⟨.polynomial 45, [117, 16, 12], ⟨39, true, (71407/200000)⟩⟩, ⟨.polynomial 101, [117, 64, 55], ⟨46, false, (159371/500000)⟩⟩, ⟨.polynomial 47, [118, 6, 31], ⟨49, true, (13187/31250)⟩⟩, ⟨.polynomial 48, [24, 16, 23], ⟨58, true, (266003/500000)⟩⟩]
def state47 : List Endpoint := [⟨58, true, (266003/500000)⟩, ⟨49, true, (13187/31250)⟩, ⟨46, false, (159371/500000)⟩, ⟨39, true, (71407/200000)⟩, ⟨38, true, (69513/200000)⟩, ⟨56, false, (200721/500000)⟩, ⟨34, false, (38911/50000)⟩, ⟨28, true, (31597/100000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 49, [22, 115, 109], ⟨235, true, (11761/31250)⟩⟩, ⟨.polynomial 118, [118, 39, 109], ⟨123, true, (56887/200000)⟩⟩, ⟨.polynomial 50, [119, 115, 18], ⟨239, true, (308297/1000000)⟩⟩, ⟨.polynomial 51, [35, 118, 33], ⟨245, true, (172169/500000)⟩⟩, ⟨.polynomial 102, [41, 92, 117], ⟨469, false, (593661/1000000)⟩⟩, ⟨.polynomial 53, [120, 15, 29], ⟨258, true, (105807/250000)⟩⟩, ⟨.polynomial 54, [44, 120, 76], ⟨127, true, (380257/1000000)⟩⟩, ⟨.polynomial 57, [116, 22, 35], ⟨359, true, (478623/1000000)⟩⟩]
def state48 : List Endpoint := [⟨359, true, (478623/1000000)⟩, ⟨127, true, (380257/1000000)⟩, ⟨258, true, (105807/250000)⟩, ⟨469, false, (593661/1000000)⟩, ⟨245, true, (172169/500000)⟩, ⟨239, true, (308297/1000000)⟩, ⟨123, true, (56887/200000)⟩, ⟨235, true, (11761/31250)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 58, [113, 65, 17], ⟨148, true, (337287/1000000)⟩⟩, ⟨.polynomial 103, [66, 42, 111], ⟨489, true, (309689/1000000)⟩⟩, ⟨.polynomial 119, [39, 34, 19], ⟨158, true, (425677/1000000)⟩⟩, ⟨.polynomial 104, [114, 35, 79], ⟨568, true, (357299/1000000)⟩⟩, ⟨.polynomial 124, [36, 40, 114], ⟨589, true, (1156/3125)⟩⟩, ⟨.polynomial 59, [17, 92], ⟨378, true, (170673/1000000)⟩⟩, ⟨.polynomial 61, [13, 104], ⟨234, true, (4457/25000)⟩⟩, ⟨.polynomial 64, [33], ⟨135, false, (809727/1000000)⟩⟩]
def state49 : List Endpoint := [⟨135, false, (809727/1000000)⟩, ⟨234, true, (4457/25000)⟩, ⟨378, true, (170673/1000000)⟩, ⟨589, true, (1156/3125)⟩, ⟨568, true, (357299/1000000)⟩, ⟨158, true, (425677/1000000)⟩, ⟨489, true, (309689/1000000)⟩, ⟨148, true, (337287/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [117, 30, 134, 138, 17, 67, 6], ⟨469, true, (203761/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [118, 31, 135, 139, 79, 10, 26], ⟨167, true, (1211/6250)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,8, false⟩, [118, 60, 57, 139, 22, 54], ⟨368, true, (163251/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 1,9, true⟩, [98, 73, 74, 140, 138, 45, 83], ⟨169, true, (106139/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [119, 1, 138, 141, 73, 20], ⟨56, true, (103781/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [120, 2, 139, 142, 141, 32, 78], ⟨467, true, (11079/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [121, 3, 140, 143, 35, 132, 11], ⟨156, true, (3707/12500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,9, false⟩, [122, 4, 141, 144, 35, 15, 10], ⟨569, true, (269109/1000000)⟩⟩]
def state50 : List Endpoint := [⟨569, true, (269109/1000000)⟩, ⟨156, true, (3707/12500)⟩, ⟨467, true, (11079/100000)⟩, ⟨56, true, (103781/500000)⟩, ⟨169, true, (106139/1000000)⟩, ⟨368, true, (163251/1000000)⟩, ⟨167, true, (1211/6250)⟩, ⟨469, true, (203761/500000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨569, true, (269109/1000000)⟩, ⟨156, true, (3707/12500)⟩, ⟨467, true, (11079/100000)⟩, ⟨56, true, (103781/500000)⟩, ⟨169, true, (106139/1000000)⟩, ⟨368, true, (163251/1000000)⟩, ⟨167, true, (1211/6250)⟩, ⟨469, true, (203761/500000)⟩, ⟨135, false, (809727/1000000)⟩, ⟨234, true, (4457/25000)⟩, ⟨378, true, (170673/1000000)⟩, ⟨568, true, (357299/1000000)⟩, ⟨489, true, (309689/1000000)⟩, ⟨148, true, (337287/1000000)⟩, ⟨359, true, (478623/1000000)⟩, ⟨127, true, (380257/1000000)⟩, ⟨258, true, (105807/250000)⟩, ⟨469, false, (593661/1000000)⟩, ⟨245, true, (172169/500000)⟩, ⟨239, true, (308297/1000000)⟩, ⟨123, true, (56887/200000)⟩, ⟨235, true, (11761/31250)⟩, ⟨58, true, (266003/500000)⟩, ⟨46, false, (159371/500000)⟩, ⟨39, true, (71407/200000)⟩, ⟨38, true, (69513/200000)⟩, ⟨56, false, (200721/500000)⟩, ⟨34, false, (38911/50000)⟩, ⟨28, true, (31597/100000)⟩, ⟨79, true, (233343/1000000)⟩, ⟨178, true, (123239/1000000)⟩, ⟨347, true, (17221/100000)⟩, ⟨15, true, (98609/500000)⟩, ⟨379, true, (54847/250000)⟩, ⟨369, true, (122297/1000000)⟩, ⟨345, true, (190273/1000000)⟩, ⟨69, true, (70869/500000)⟩, ⟨46, true, (153139/1000000)⟩, ⟨237, true, (11897/62500)⟩, ⟨149, true, (3339/31250)⟩, ⟨578, true, (22137/200000)⟩, ⟨57, true, (205119/1000000)⟩, ⟨139, true, (28209/200000)⟩, ⟨129, true, (21999/200000)⟩, ⟨457, true, (96199/1000000)⟩, ⟨247, true, (155139/1000000)⟩, ⟨248, true, (30639/200000)⟩, ⟨246, true, (73711/500000)⟩, ⟨126, true, (19687/200000)⟩, ⟨356, true, (353897/1000000)⟩, ⟨279, true, (45837/125000)⟩, ⟨259, true, (444313/1000000)⟩, ⟨14, true, (41269/100000)⟩, ⟨13, true, (160239/500000)⟩, ⟨249, true, (177471/250000)⟩, ⟨124, true, (177471/250000)⟩, ⟨35, true, (89921/125000)⟩, ⟨478, true, (15131/125000)⟩, ⟨468, true, (163813/1000000)⟩, ⟨279, false, (545293/1000000)⟩, ⟨127, false, (148109/250000)⟩, ⟨37, false, (520651/1000000)⟩, ⟨237, false, (160961/500000)⟩, ⟨589, false, (289176486897/500000000000)⟩, ⟨359, false, (356809/500000)⟩, ⟨349, false, (787056351047/1000000000000)⟩, ⟨345, false, (53784332439/125000000000)⟩, ⟨128, false, (19240418647/25000000000)⟩, ⟨259, false, (356809/500000)⟩, ⟨258, false, (304116158583/500000000000)⟩, ⟨249, false, (13032545921/15625000000)⟩, ⟨124, false, (862467927443/1000000000000)⟩, ⟨245, false, (67299825369/125000000000)⟩, ⟨239, false, (253961/500000)⟩, ⟨123, false, (345132999/781250000)⟩, ⟨235, false, (253961/500000)⟩, ⟨234, false, (215445020779/500000000000)⟩, ⟨58, false, (393746358137/500000000000)⟩, ⟨15, false, (117124227357/200000000000)⟩, ⟨14, false, (138063/200000)⟩, ⟨45, false, (303510717279/500000000000)⟩, ⟨38, false, (385473714229/687500000000)⟩, ⟨35, false, (848339/1000000)⟩, ⟨28, false, (182051047257/343750000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (887009203/1562500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (142411632181/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 29, 30, 31, 32, 33, 35, 37, 39, 40, 42, 44, 45, 46, 47, 48, 49, 50, 51, 54, 56, 58, 61, 62, 66, 68, 69, 70, 72, 75, 76, 77, 81, 84, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 2,8, false⟩, [80, 44, 41, 102, 28, 46, 16], ⟨278, true, (110181/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [81, 45, 42, 103, 101, 59, 12], ⟨678, true, (7871/50000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [77, 93, 99, 40, 106, 105, 28], ⟨67, false, (220379/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,8, true⟩, [78, 94, 100, 41, 31, 28, 80], ⟨78, false, (188811/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 2,4, true⟩, [79, 95, 101, 42, 13, 76], ⟨247, false, (77149/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 3,1, false⟩, [80, 96, 102, 43, 25, 13], ⟨137, false, (461127/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 4,5, false⟩, [81, 97, 103, 44, 24, 41], ⟨457, true, (48943/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,9, false⟩, [82, 98, 104, 45, 58, 21], ⟨579, true, (42247/250000)⟩⟩]
def state51 : List Endpoint := [⟨579, true, (42247/250000)⟩, ⟨457, true, (48943/500000)⟩, ⟨137, false, (461127/1000000)⟩, ⟨247, false, (77149/250000)⟩, ⟨78, false, (188811/500000)⟩, ⟨67, false, (220379/1000000)⟩, ⟨678, true, (7871/50000)⟩, ⟨278, true, (110181/500000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [83, 99, 105, 46, 51, 50, 94], ⟨179, true, (26227/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [83, 99, 57, 108, 59, 42, 0], ⟨679, true, (185527/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [83, 44, 105, 109, 115, 63, 111], ⟨16, true, (2693/20000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [82, 98, 26, 56, 65, 50], ⟨479, true, (47883/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [82, 19, 107, 59, 67, 55], ⟨126, true, (98593/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [83, 1, 63, 58, 118, 65, 114], ⟨17, true, (58387/250000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 3,4, true⟩, [83, 54, 13, 111, 90, 80, 107], ⟨347, false, (87641/250000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,8, true⟩, [75, 21, 111, 2, 61, 28, 72], ⟨468, true, (82753/500000)⟩⟩]
def state52 : List Endpoint := [⟨468, true, (82753/500000)⟩, ⟨347, false, (87641/250000)⟩, ⟨17, true, (58387/250000)⟩, ⟨126, true, (98593/1000000)⟩, ⟨479, true, (47883/500000)⟩, ⟨16, true, (2693/20000)⟩, ⟨679, true, (185527/1000000)⟩, ⟨179, true, (26227/250000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(2,7,9), 6, 2,4, false⟩, [75, 6, 111, 112, 61, 70], ⟨246, true, (14753/100000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 3,9, true⟩, [76, 7, 112, 113, 90, 50], ⟨369, false, (297253/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 4,7, true⟩, [77, 8, 113, 114, 13, 6], ⟨467, false, (187001/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 4,8, true⟩, [83, 11, 52, 110, 112, 108, 31], ⟨478, true, (121239/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,4, false⟩, [37, 10, 8, 22, 3, 74], ⟨247, true, (78139/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [84, 105, 13, 61, 77, 46, 45], ⟨37, true, (409163/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,6, false⟩, [85, 106, 14, 62, 25, 122, 58], ⟨67, true, (120749/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [86, 107, 15, 63, 72, 28, 57], ⟨367, true, (10719/62500)⟩⟩]
def state53 : List Endpoint := [⟨367, true, (10719/62500)⟩, ⟨67, true, (120749/1000000)⟩, ⟨37, true, (409163/1000000)⟩, ⟨247, true, (78139/500000)⟩, ⟨478, true, (121239/1000000)⟩, ⟨467, false, (187001/1000000)⟩, ⟨369, false, (297253/1000000)⟩, ⟨246, true, (14753/100000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨367, true, (10719/62500)⟩, ⟨67, true, (120749/1000000)⟩, ⟨37, true, (409163/1000000)⟩, ⟨247, true, (78139/500000)⟩, ⟨478, true, (121239/1000000)⟩, ⟨467, false, (187001/1000000)⟩, ⟨369, false, (297253/1000000)⟩, ⟨246, true, (14753/100000)⟩, ⟨468, true, (82753/500000)⟩, ⟨347, false, (87641/250000)⟩, ⟨17, true, (58387/250000)⟩, ⟨126, true, (98593/1000000)⟩, ⟨479, true, (47883/500000)⟩, ⟨16, true, (2693/20000)⟩, ⟨679, true, (185527/1000000)⟩, ⟨179, true, (26227/250000)⟩, ⟨579, true, (42247/250000)⟩, ⟨457, true, (48943/500000)⟩, ⟨137, false, (461127/1000000)⟩, ⟨78, false, (188811/500000)⟩, ⟨67, false, (220379/1000000)⟩, ⟨678, true, (7871/50000)⟩, ⟨278, true, (110181/500000)⟩, ⟨569, true, (269109/1000000)⟩, ⟨156, true, (3707/12500)⟩, ⟨467, true, (11079/100000)⟩, ⟨169, true, (106139/1000000)⟩, ⟨368, true, (163251/1000000)⟩, ⟨167, true, (1211/6250)⟩, ⟨135, false, (809727/1000000)⟩, ⟨234, true, (4457/25000)⟩, ⟨378, true, (170673/1000000)⟩, ⟨239, true, (308297/1000000)⟩, ⟨235, true, (11761/31250)⟩, ⟨58, true, (266003/500000)⟩, ⟨46, false, (159371/500000)⟩, ⟨56, false, (200721/500000)⟩, ⟨34, false, (38911/50000)⟩, ⟨79, true, (233343/1000000)⟩, ⟨178, true, (123239/1000000)⟩, ⟨347, true, (17221/100000)⟩, ⟨15, true, (98609/500000)⟩, ⟨379, true, (54847/250000)⟩, ⟨345, true, (190273/1000000)⟩, ⟨46, true, (153139/1000000)⟩, ⟨149, true, (3339/31250)⟩, ⟨578, true, (22137/200000)⟩, ⟨129, true, (21999/200000)⟩, ⟨279, false, (545293/1000000)⟩, ⟨127, false, (148109/250000)⟩, ⟨37, false, (520651/1000000)⟩, ⟨237, false, (160961/500000)⟩, ⟨589, false, (289176486897/500000000000)⟩, ⟨359, false, (356809/500000)⟩, ⟨349, false, (787056351047/1000000000000)⟩, ⟨345, false, (53784332439/125000000000)⟩, ⟨128, false, (19240418647/25000000000)⟩, ⟨259, false, (356809/500000)⟩, ⟨258, false, (304116158583/500000000000)⟩, ⟨249, false, (13032545921/15625000000)⟩, ⟨124, false, (862467927443/1000000000000)⟩, ⟨245, false, (67299825369/125000000000)⟩, ⟨239, false, (253961/500000)⟩, ⟨123, false, (345132999/781250000)⟩, ⟨235, false, (253961/500000)⟩, ⟨234, false, (215445020779/500000000000)⟩, ⟨58, false, (393746358137/500000000000)⟩, ⟨15, false, (117124227357/200000000000)⟩, ⟨14, false, (138063/200000)⟩, ⟨45, false, (303510717279/500000000000)⟩, ⟨38, false, (385473714229/687500000000)⟩, ⟨35, false, (848339/1000000)⟩, ⟨28, false, (182051047257/343750000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (887009203/1562500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (142411632181/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 28, 29, 30, 32, 33, 34, 43, 45, 46, 47, 50, 51, 53, 54, 55, 56, 57, 59, 61, 63, 64, 67, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.polynomial 0, [1, 74], ⟨35, true, (720599/1000000)⟩⟩, ⟨.polynomial 65, [86, 26], ⟨124, true, (8883/12500)⟩⟩, ⟨.polynomial 66, [87, 27], ⟨249, true, (8883/12500)⟩⟩, ⟨.polynomial 67, [96, 47, 10], ⟨24, true, (393669/1000000)⟩⟩, ⟨.polynomial 68, [97, 5, 89], ⟨27, true, (306749/1000000)⟩⟩, ⟨.polynomial 125, [76, 7, 85], ⟨57, false, (5409/15625)⟩⟩, ⟨.polynomial 70, [98, 19, 85], ⟨13, true, (6413/20000)⟩⟩, ⟨.polynomial 71, [99, 96, 34], ⟨38, true, (349251/1000000)⟩⟩]
def state54 : List Endpoint := [⟨38, true, (349251/1000000)⟩, ⟨13, true, (6413/20000)⟩, ⟨57, false, (5409/15625)⟩, ⟨27, true, (306749/1000000)⟩, ⟨24, true, (393669/1000000)⟩, ⟨249, true, (8883/12500)⟩, ⟨124, true, (8883/12500)⟩, ⟨35, true, (720599/1000000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 72, [99, 18, 84], ⟨14, true, (104887/250000)⟩⟩, ⟨.polynomial 3, [12, 95, 26], ⟨245, true, (86791/250000)⟩⟩, ⟨.polynomial 107, [69, 17, 94], ⟨469, false, (593553/1000000)⟩⟩, ⟨.polynomial 120, [98, 22, 35], ⟨125, true, (488153/1000000)⟩⟩, ⟨.polynomial 4, [99, 96, 35], ⟨259, true, (455109/1000000)⟩⟩, ⟨.polynomial 74, [98, 97, 27], ⟨279, true, (371527/1000000)⟩⟩, ⟨.polynomial 108, [54, 56, 26], ⟨349, true, (121841/250000)⟩⟩, ⟨.polynomial 75, [95, 15, 89], ⟨356, true, (5586/15625)⟩⟩]
def state55 : List Endpoint := [⟨356, true, (5586/15625)⟩, ⟨349, true, (121841/250000)⟩, ⟨279, true, (371527/1000000)⟩, ⟨259, true, (455109/1000000)⟩, ⟨125, true, (488153/1000000)⟩, ⟨469, false, (593553/1000000)⟩, ⟨245, true, (86791/250000)⟩, ⟨14, true, (104887/250000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 76, [96, 58, 32], ⟨359, true, (15043/31250)⟩⟩, ⟨.polynomial 77, [93, 21, 56], ⟨148, true, (168739/500000)⟩⟩, ⟨.polynomial 78, [22, 30, 91], ⟨489, true, (62001/200000)⟩⟩, ⟨.polynomial 126, [93, 65, 40], ⟨568, true, (72221/200000)⟩⟩, ⟨.polynomial 5, [19, 109, 112, 54, 90], ⟨56, true, (103883/500000)⟩⟩, ⟨.polynomial 79, [19, 105, 28, 68, 80], ⟨126, true, (98691/1000000)⟩⟩, ⟨.polynomial 80, [25, 106, 19, 107, 70], ⟨246, true, (147853/1000000)⟩⟩, ⟨.polynomial 8, [22, 105, 15, 66, 60], ⟨358, true, (34301/200000)⟩⟩]
def state56 : List Endpoint := [⟨358, true, (34301/200000)⟩, ⟨246, true, (147853/1000000)⟩, ⟨126, true, (98691/1000000)⟩, ⟨56, true, (103883/500000)⟩, ⟨568, true, (72221/200000)⟩, ⟨489, true, (62001/200000)⟩, ⟨148, true, (168739/500000)⟩, ⟨359, true, (15043/31250)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 13, [54, 5, 21, 106, 78], ⟨248, true, (154191/1000000)⟩⟩, ⟨.polynomial 82, [28, 70, 22, 101, 85], ⟨479, true, (95989/1000000)⟩⟩, ⟨.polynomial 111, [3, 0, 23, 51, 15], ⟨247, true, (31311/200000)⟩⟩, ⟨.polynomial 83, [26, 102, 68, 10, 56], ⟨59, true, (200007/1000000)⟩⟩, ⟨.polynomial 121, [18, 108, 114, 71, 92], ⟨457, true, (24601/250000)⟩⟩, ⟨.polynomial 15, [17, 109, 115, 110, 93], ⟨157, true, (193323/1000000)⟩⟩, ⟨.polynomial 85, [116, 13, 17, 110, 94], ⟨579, true, (171469/1000000)⟩⟩, ⟨.polynomial 16, [125, 76, 121, 29, 99], ⟨129, true, (27533/250000)⟩⟩]
def state57 : List Endpoint := [⟨129, true, (27533/250000)⟩, ⟨579, true, (171469/1000000)⟩, ⟨157, true, (193323/1000000)⟩, ⟨457, true, (24601/250000)⟩, ⟨59, true, (200007/1000000)⟩, ⟨247, true, (31311/200000)⟩, ⟨479, true, (95989/1000000)⟩, ⟨248, true, (154191/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 17, [25, 107, 122, 113, 99], ⟨139, true, (8817/62500)⟩⟩, ⟨.polynomial 127, [125, 13, 122, 17, 69], ⟨368, true, (41619/250000)⟩⟩, ⟨.polynomial 122, [29, 114, 36, 120, 85], ⟨57, true, (206819/1000000)⟩⟩, ⟨.polynomial 122, [30, 115, 37, 121, 29], ⟨237, true, (192329/1000000)⟩⟩, ⟨.polynomial 112, [122, 67, 58, 116, 87], ⟨578, true, (56483/500000)⟩⟩, ⟨.polynomial 20, [34, 112, 5, 114, 94], ⟨149, true, (26741/250000)⟩⟩, ⟨.polynomial 86, [36, 127, 20, 131, 13, 51, 94], ⟨46, true, (15363/100000)⟩⟩, ⟨.polynomial 87, [1, 132, 7, 0, 36, 52, 99], ⟨69, true, (142097/1000000)⟩⟩]
def state58 : List Endpoint := [⟨69, true, (142097/1000000)⟩, ⟨46, true, (15363/100000)⟩, ⟨149, true, (26741/250000)⟩, ⟨578, true, (56483/500000)⟩, ⟨237, true, (192329/1000000)⟩, ⟨57, true, (206819/1000000)⟩, ⟨368, true, (41619/250000)⟩, ⟨139, true, (8817/62500)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨69, true, (142097/1000000)⟩, ⟨46, true, (15363/100000)⟩, ⟨149, true, (26741/250000)⟩, ⟨578, true, (56483/500000)⟩, ⟨237, true, (192329/1000000)⟩, ⟨57, true, (206819/1000000)⟩, ⟨368, true, (41619/250000)⟩, ⟨139, true, (8817/62500)⟩, ⟨129, true, (27533/250000)⟩, ⟨579, true, (171469/1000000)⟩, ⟨157, true, (193323/1000000)⟩, ⟨457, true, (24601/250000)⟩, ⟨59, true, (200007/1000000)⟩, ⟨247, true, (31311/200000)⟩, ⟨479, true, (95989/1000000)⟩, ⟨248, true, (154191/1000000)⟩, ⟨358, true, (34301/200000)⟩, ⟨246, true, (147853/1000000)⟩, ⟨126, true, (98691/1000000)⟩, ⟨56, true, (103883/500000)⟩, ⟨489, true, (62001/200000)⟩, ⟨356, true, (5586/15625)⟩, ⟨349, true, (121841/250000)⟩, ⟨279, true, (371527/1000000)⟩, ⟨259, true, (455109/1000000)⟩, ⟨14, true, (104887/250000)⟩, ⟨38, true, (349251/1000000)⟩, ⟨13, true, (6413/20000)⟩, ⟨24, true, (393669/1000000)⟩, ⟨249, true, (8883/12500)⟩, ⟨124, true, (8883/12500)⟩, ⟨35, true, (720599/1000000)⟩, ⟨367, true, (10719/62500)⟩, ⟨67, true, (120749/1000000)⟩, ⟨37, true, (409163/1000000)⟩, ⟨478, true, (121239/1000000)⟩, ⟨467, false, (187001/1000000)⟩, ⟨369, false, (297253/1000000)⟩, ⟨468, true, (82753/500000)⟩, ⟨347, false, (87641/250000)⟩, ⟨17, true, (58387/250000)⟩, ⟨179, true, (26227/250000)⟩, ⟨137, false, (461127/1000000)⟩, ⟨78, false, (188811/500000)⟩, ⟨67, false, (220379/1000000)⟩, ⟨678, true, (7871/50000)⟩, ⟨169, true, (106139/1000000)⟩, ⟨167, true, (1211/6250)⟩, ⟨234, true, (4457/25000)⟩, ⟨378, true, (170673/1000000)⟩, ⟨239, true, (308297/1000000)⟩, ⟨235, true, (11761/31250)⟩, ⟨46, false, (159371/500000)⟩, ⟨79, true, (233343/1000000)⟩, ⟨279, false, (545293/1000000)⟩, ⟨127, false, (148109/250000)⟩, ⟨37, false, (520651/1000000)⟩, ⟨237, false, (160961/500000)⟩, ⟨589, false, (289176486897/500000000000)⟩, ⟨359, false, (356809/500000)⟩, ⟨349, false, (787056351047/1000000000000)⟩, ⟨345, false, (53784332439/125000000000)⟩, ⟨128, false, (19240418647/25000000000)⟩, ⟨259, false, (356809/500000)⟩, ⟨258, false, (304116158583/500000000000)⟩, ⟨249, false, (13032545921/15625000000)⟩, ⟨124, false, (862467927443/1000000000000)⟩, ⟨245, false, (67299825369/125000000000)⟩, ⟨239, false, (253961/500000)⟩, ⟨123, false, (345132999/781250000)⟩, ⟨235, false, (253961/500000)⟩, ⟨234, false, (215445020779/500000000000)⟩, ⟨58, false, (393746358137/500000000000)⟩, ⟨15, false, (117124227357/200000000000)⟩, ⟨14, false, (138063/200000)⟩, ⟨45, false, (303510717279/500000000000)⟩, ⟨38, false, (385473714229/687500000000)⟩, ⟨35, false, (848339/1000000)⟩, ⟨28, false, (182051047257/343750000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (887009203/1562500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (142411632181/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 24, 25, 26, 27, 31, 32, 33, 36, 37, 38, 39, 40, 41, 42, 44, 45, 46, 48, 49, 50, 55, 58, 59, 60, 61, 66, 68, 70, 71, 72, 73, 75, 78, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.polynomial 88, [88, 0, 20, 98, 22, 95, 52], ⟨389, true, (274109/1000000)⟩⟩, ⟨.polynomial 89, [85, 35, 17, 98, 89, 6, 44], ⟨345, true, (9697/50000)⟩⟩, ⟨.polynomial 90, [90, 55, 22, 36, 1, 99, 62], ⟨78, true, (110561/500000)⟩⟩, ⟨.polynomial 27, [88, 32, 49, 51, 10, 20, 69], ⟨369, true, (1918/15625)⟩⟩, ⟨.polynomial 114, [53, 28, 83, 55, 3, 96, 68], ⟨379, true, (113581/500000)⟩⟩, ⟨.polynomial 91, [54, 104, 2, 99, 31, 96, 61], ⟨268, true, (132367/1000000)⟩⟩, ⟨.polynomial 92, [87, 104, 102, 27, 18, 91, 43], ⟨15, true, (203521/1000000)⟩⟩, ⟨.polynomial 123, [0, 2, 88, 41, 103, 93, 49], ⟨59, true, (40307/200000)⟩⟩]
def state59 : List Endpoint := [⟨59, true, (40307/200000)⟩, ⟨15, true, (203521/1000000)⟩, ⟨268, true, (132367/1000000)⟩, ⟨379, true, (113581/500000)⟩, ⟨369, true, (1918/15625)⟩, ⟨78, true, (110561/500000)⟩, ⟨345, true, (9697/50000)⟩, ⟨389, true, (274109/1000000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 94, [39, 43, 24, 105, 34, 19, 80], ⟨347, true, (43709/250000)⟩⟩, ⟨.polynomial 95, [57, 88, 38, 58, 59, 44, 69], ⟨278, true, (111329/500000)⟩⟩, ⟨.polynomial 96, [40, 89, 12, 0, 18, 45, 75], ⟨178, true, (61899/500000)⟩⟩, ⟨.polynomial 116, [39, 52, 36, 34, 111, 25, 77], ⟨79, true, (59741/250000)⟩⟩, ⟨.polynomial 98, [111, 107, 6], ⟨28, true, (318367/1000000)⟩⟩, ⟨.polynomial 99, [69, 110, 52], ⟨34, false, (155643/200000)⟩⟩, ⟨.polynomial 100, [91, 112, 35], ⟨56, false, (79567/200000)⟩⟩, ⟨.polynomial 44, [113, 110, 21], ⟨38, true, (88119/250000)⟩⟩]
def state60 : List Endpoint := [⟨38, true, (88119/250000)⟩, ⟨56, false, (79567/200000)⟩, ⟨34, false, (155643/200000)⟩, ⟨28, true, (318367/1000000)⟩, ⟨79, true, (59741/250000)⟩, ⟨178, true, (61899/500000)⟩, ⟨278, true, (111329/500000)⟩, ⟨347, true, (43709/250000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 45, [114, 16, 12], ⟨39, true, (357849/1000000)⟩⟩, ⟨.polynomial 101, [114, 61, 53], ⟨46, false, (15719/50000)⟩⟩, ⟨.polynomial 47, [115, 6, 32], ⟨49, true, (427953/1000000)⟩⟩, ⟨.polynomial 48, [24, 16, 22], ⟨58, true, (540907/1000000)⟩⟩, ⟨.polynomial 49, [24, 112, 106], ⟨235, true, (378329/1000000)⟩⟩, ⟨.polynomial 118, [115, 39, 106], ⟨123, true, (284691/1000000)⟩⟩, ⟨.polynomial 50, [116, 112, 18], ⟨239, true, (19297/62500)⟩⟩, ⟨.polynomial 51, [36, 115, 34], ⟨245, true, (347959/1000000)⟩⟩]
def state61 : List Endpoint := [⟨245, true, (347959/1000000)⟩, ⟨239, true, (19297/62500)⟩, ⟨123, true, (284691/1000000)⟩, ⟨235, true, (378329/1000000)⟩, ⟨58, true, (540907/1000000)⟩, ⟨49, true, (427953/1000000)⟩, ⟨46, false, (15719/50000)⟩, ⟨39, true, (357849/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 102, [41, 89, 114], ⟨469, false, (59323/100000)⟩⟩, ⟨.polynomial 53, [117, 15, 28], ⟨258, true, (26789/62500)⟩⟩, ⟨.polynomial 54, [44, 117, 73], ⟨127, true, (385451/1000000)⟩⟩, ⟨.polynomial 57, [113, 22, 36], ⟨359, true, (491631/1000000)⟩⟩, ⟨.polynomial 58, [110, 63, 17], ⟨148, true, (338037/1000000)⟩⟩, ⟨.polynomial 103, [64, 43, 108], ⟨489, true, (77557/250000)⟩⟩, ⟨.polynomial 119, [40, 33, 19], ⟨158, true, (430087/1000000)⟩⟩, ⟨.polynomial 104, [111, 34, 76], ⟨568, true, (181693/500000)⟩⟩]
def state62 : List Endpoint := [⟨568, true, (181693/500000)⟩, ⟨158, true, (430087/1000000)⟩, ⟨489, true, (77557/250000)⟩, ⟨148, true, (338037/1000000)⟩, ⟨359, true, (491631/1000000)⟩, ⟨127, true, (385451/1000000)⟩, ⟨258, true, (26789/62500)⟩, ⟨469, false, (59323/100000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 124, [35, 41, 111], ⟨589, true, (75487/200000)⟩⟩, ⟨.polynomial 59, [17, 89], ⟨378, true, (34617/200000)⟩⟩, ⟨.polynomial 61, [13, 101], ⟨234, true, (11201/62500)⟩⟩, ⟨.polynomial 64, [33], ⟨135, false, (40303/50000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [114, 30, 131, 135, 17, 65, 6], ⟨469, true, (81993/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [115, 31, 132, 136, 77, 10, 26], ⟨167, true, (7887/40000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,8, false⟩, [115, 59, 57, 136, 22, 54], ⟨368, true, (8367/50000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 2,3, false⟩, [116, 125, 44, 73, 140, 18], ⟨237, true, (192667/1000000)⟩⟩]
def state63 : List Endpoint := [⟨237, true, (192667/1000000)⟩, ⟨368, true, (8367/50000)⟩, ⟨167, true, (7887/40000)⟩, ⟨469, true, (81993/200000)⟩, ⟨135, false, (40303/50000)⟩, ⟨234, true, (11201/62500)⟩, ⟨378, true, (34617/200000)⟩, ⟨589, true, (75487/200000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def kept64 : List Endpoint := [⟨237, true, (192667/1000000)⟩, ⟨368, true, (8367/50000)⟩, ⟨167, true, (7887/40000)⟩, ⟨469, true, (81993/200000)⟩, ⟨135, false, (40303/50000)⟩, ⟨234, true, (11201/62500)⟩, ⟨378, true, (34617/200000)⟩, ⟨589, true, (75487/200000)⟩, ⟨568, true, (181693/500000)⟩, ⟨158, true, (430087/1000000)⟩, ⟨489, true, (77557/250000)⟩, ⟨148, true, (338037/1000000)⟩, ⟨359, true, (491631/1000000)⟩, ⟨127, true, (385451/1000000)⟩, ⟨258, true, (26789/62500)⟩, ⟨469, false, (59323/100000)⟩, ⟨245, true, (347959/1000000)⟩, ⟨239, true, (19297/62500)⟩, ⟨123, true, (284691/1000000)⟩, ⟨58, true, (540907/1000000)⟩, ⟨46, false, (15719/50000)⟩, ⟨39, true, (357849/1000000)⟩, ⟨38, true, (88119/250000)⟩, ⟨56, false, (79567/200000)⟩, ⟨34, false, (155643/200000)⟩, ⟨28, true, (318367/1000000)⟩, ⟨79, true, (59741/250000)⟩, ⟨178, true, (61899/500000)⟩, ⟨347, true, (43709/250000)⟩, ⟨59, true, (40307/200000)⟩, ⟨15, true, (203521/1000000)⟩, ⟨379, true, (113581/500000)⟩, ⟨369, true, (1918/15625)⟩, ⟨345, true, (9697/50000)⟩, ⟨69, true, (142097/1000000)⟩, ⟨46, true, (15363/100000)⟩, ⟨149, true, (26741/250000)⟩, ⟨578, true, (56483/500000)⟩, ⟨57, true, (206819/1000000)⟩, ⟨139, true, (8817/62500)⟩, ⟨129, true, (27533/250000)⟩, ⟨457, true, (24601/250000)⟩, ⟨247, true, (31311/200000)⟩, ⟨248, true, (154191/1000000)⟩, ⟨246, true, (147853/1000000)⟩, ⟨126, true, (98691/1000000)⟩, ⟨356, true, (5586/15625)⟩, ⟨279, true, (371527/1000000)⟩, ⟨259, true, (455109/1000000)⟩, ⟨14, true, (104887/250000)⟩, ⟨13, true, (6413/20000)⟩, ⟨249, true, (8883/12500)⟩, ⟨124, true, (8883/12500)⟩, ⟨35, true, (720599/1000000)⟩, ⟨367, true, (10719/62500)⟩, ⟨67, true, (120749/1000000)⟩, ⟨478, true, (121239/1000000)⟩, ⟨468, true, (82753/500000)⟩, ⟨179, true, (26227/250000)⟩, ⟨279, false, (545293/1000000)⟩, ⟨127, false, (148109/250000)⟩, ⟨37, false, (520651/1000000)⟩, ⟨237, false, (160961/500000)⟩, ⟨589, false, (289176486897/500000000000)⟩, ⟨359, false, (356809/500000)⟩, ⟨349, false, (787056351047/1000000000000)⟩, ⟨345, false, (53784332439/125000000000)⟩, ⟨128, false, (19240418647/25000000000)⟩, ⟨259, false, (356809/500000)⟩, ⟨258, false, (304116158583/500000000000)⟩, ⟨249, false, (13032545921/15625000000)⟩, ⟨124, false, (862467927443/1000000000000)⟩, ⟨245, false, (67299825369/125000000000)⟩, ⟨239, false, (253961/500000)⟩, ⟨123, false, (345132999/781250000)⟩, ⟨235, false, (253961/500000)⟩, ⟨234, false, (215445020779/500000000000)⟩, ⟨58, false, (393746358137/500000000000)⟩, ⟨15, false, (117124227357/200000000000)⟩, ⟨14, false, (138063/200000)⟩, ⟨45, false, (303510717279/500000000000)⟩, ⟨38, false, (385473714229/687500000000)⟩, ⟨35, false, (848339/1000000)⟩, ⟨28, false, (182051047257/343750000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (887009203/1562500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (142411632181/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked64 : references state63 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 33, 35, 36, 38, 40, 41, 42, 43, 45, 47, 48, 51, 53, 55, 57, 58, 61, 63, 64, 65, 67, 69, 70, 71, 72, 73, 75, 78, 81, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141] = some kept64 := by decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 1,9, true⟩, [61, 54, 55, 103, 101, 39, 58], ⟨169, true, (4251/40000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [82, 2, 101, 104, 54, 20], ⟨56, true, (104621/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [83, 3, 102, 105, 104, 30, 58], ⟨467, true, (111257/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [84, 4, 103, 106, 33, 95, 12], ⟨156, true, (301503/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,9, false⟩, [85, 5, 104, 107, 33, 16, 11], ⟨569, true, (69707/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,8, false⟩, [85, 46, 43, 107, 30, 48, 19], ⟨278, true, (4457/20000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [86, 47, 44, 108, 106, 63, 14], ⟨678, true, (19891/125000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [82, 98, 104, 7, 111, 110, 30], ⟨67, false, (218093/1000000)⟩⟩]
def state64 : List Endpoint := [⟨67, false, (218093/1000000)⟩, ⟨678, true, (19891/125000)⟩, ⟨278, true, (4457/20000)⟩, ⟨569, true, (69707/250000)⟩, ⟨156, true, (301503/1000000)⟩, ⟨467, true, (111257/1000000)⟩, ⟨56, true, (104621/500000)⟩, ⟨169, true, (4251/40000)⟩] ++ kept64
theorem checked64 : replayWithCorners facts clauses kept64 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 0,8, true⟩, [83, 99, 105, 8, 33, 30, 85], ⟨78, false, (94071/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 2,4, true⟩, [84, 100, 106, 9, 14, 81], ⟨247, false, (38553/125000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 3,1, false⟩, [85, 101, 107, 10, 28, 14], ⟨137, false, (114689/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 4,5, false⟩, [86, 102, 108, 11, 27, 44], ⟨457, true, (99221/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,9, false⟩, [87, 103, 109, 12, 60, 24], ⟨579, true, (173347/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [88, 104, 110, 13, 53, 52, 99], ⟨179, true, (52469/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [88, 104, 59, 113, 61, 45, 0], ⟨679, true, (47091/250000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [88, 47, 110, 114, 120, 65, 116], ⟨16, true, (67341/500000)⟩⟩]
def state65 : List Endpoint := [⟨16, true, (67341/500000)⟩, ⟨679, true, (47091/250000)⟩, ⟨179, true, (52469/500000)⟩, ⟨579, true, (173347/1000000)⟩, ⟨457, true, (99221/1000000)⟩, ⟨137, false, (114689/250000)⟩, ⟨247, false, (38553/125000)⟩, ⟨78, false, (94071/250000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [87, 103, 29, 58, 67, 52], ⟨479, true, (24011/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [87, 20, 112, 61, 69, 57], ⟨126, true, (49379/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [88, 1, 65, 60, 123, 67, 119], ⟨17, true, (119227/500000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 3,4, true⟩, [88, 56, 13, 116, 95, 85, 112], ⟨347, false, (350561/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,8, true⟩, [80, 22, 116, 2, 63, 31, 76], ⟨468, true, (83119/500000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,4, false⟩, [80, 6, 116, 117, 63, 72], ⟨246, true, (1479/10000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 3,9, true⟩, [81, 7, 117, 118, 95, 53], ⟨369, false, (295927/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 4,7, true⟩, [82, 8, 118, 119, 13, 6], ⟨467, false, (4671/25000)⟩⟩]
def state66 : List Endpoint := [⟨467, false, (4671/25000)⟩, ⟨369, false, (295927/1000000)⟩, ⟨246, true, (1479/10000)⟩, ⟨468, true, (83119/500000)⟩, ⟨347, false, (350561/1000000)⟩, ⟨17, true, (119227/500000)⟩, ⟨126, true, (49379/500000)⟩, ⟨479, true, (24011/250000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 4,8, true⟩, [88, 11, 55, 115, 117, 113, 34], ⟨478, true, (121309/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,4, false⟩, [40, 10, 8, 22, 3, 76], ⟨247, true, (157221/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [89, 110, 13, 63, 79, 48, 47], ⟨37, true, (5159/12500)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,6, false⟩, [90, 111, 14, 64, 25, 127, 61], ⟨67, true, (121281/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [91, 112, 15, 65, 74, 29, 60], ⟨367, true, (21733/125000)⟩⟩, ⟨.polynomial 0, [1, 114], ⟨35, true, (721131/1000000)⟩⟩, ⟨.polynomial 65, [126, 27], ⟨124, true, (711107/1000000)⟩⟩, ⟨.polynomial 66, [127, 28], ⟨249, true, (711107/1000000)⟩⟩]
def state67 : List Endpoint := [⟨249, true, (711107/1000000)⟩, ⟨124, true, (711107/1000000)⟩, ⟨35, true, (721131/1000000)⟩, ⟨367, true, (21733/125000)⟩, ⟨67, true, (121281/1000000)⟩, ⟨37, true, (5159/12500)⟩, ⟨247, true, (157221/1000000)⟩, ⟨478, true, (121309/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def kept68 : List Endpoint := [⟨249, true, (711107/1000000)⟩, ⟨124, true, (711107/1000000)⟩, ⟨35, true, (721131/1000000)⟩, ⟨367, true, (21733/125000)⟩, ⟨67, true, (121281/1000000)⟩, ⟨37, true, (5159/12500)⟩, ⟨247, true, (157221/1000000)⟩, ⟨478, true, (121309/1000000)⟩, ⟨467, false, (4671/25000)⟩, ⟨369, false, (295927/1000000)⟩, ⟨246, true, (1479/10000)⟩, ⟨468, true, (83119/500000)⟩, ⟨347, false, (350561/1000000)⟩, ⟨17, true, (119227/500000)⟩, ⟨126, true, (49379/500000)⟩, ⟨479, true, (24011/250000)⟩, ⟨16, true, (67341/500000)⟩, ⟨679, true, (47091/250000)⟩, ⟨179, true, (52469/500000)⟩, ⟨579, true, (173347/1000000)⟩, ⟨457, true, (99221/1000000)⟩, ⟨137, false, (114689/250000)⟩, ⟨78, false, (94071/250000)⟩, ⟨67, false, (218093/1000000)⟩, ⟨678, true, (19891/125000)⟩, ⟨278, true, (4457/20000)⟩, ⟨569, true, (69707/250000)⟩, ⟨156, true, (301503/1000000)⟩, ⟨467, true, (111257/1000000)⟩, ⟨169, true, (4251/40000)⟩, ⟨237, true, (192667/1000000)⟩, ⟨368, true, (8367/50000)⟩, ⟨167, true, (7887/40000)⟩, ⟨135, false, (40303/50000)⟩, ⟨234, true, (11201/62500)⟩, ⟨378, true, (34617/200000)⟩, ⟨239, true, (19297/62500)⟩, ⟨58, true, (540907/1000000)⟩, ⟨46, false, (15719/50000)⟩, ⟨56, false, (79567/200000)⟩, ⟨34, false, (155643/200000)⟩, ⟨79, true, (59741/250000)⟩, ⟨178, true, (61899/500000)⟩, ⟨347, true, (43709/250000)⟩, ⟨15, true, (203521/1000000)⟩, ⟨379, true, (113581/500000)⟩, ⟨345, true, (9697/50000)⟩, ⟨46, true, (15363/100000)⟩, ⟨149, true, (26741/250000)⟩, ⟨578, true, (56483/500000)⟩, ⟨129, true, (27533/250000)⟩, ⟨279, false, (545293/1000000)⟩, ⟨127, false, (148109/250000)⟩, ⟨37, false, (520651/1000000)⟩, ⟨237, false, (160961/500000)⟩, ⟨589, false, (289176486897/500000000000)⟩, ⟨359, false, (356809/500000)⟩, ⟨349, false, (787056351047/1000000000000)⟩, ⟨345, false, (53784332439/125000000000)⟩, ⟨128, false, (19240418647/25000000000)⟩, ⟨259, false, (356809/500000)⟩, ⟨258, false, (304116158583/500000000000)⟩, ⟨249, false, (13032545921/15625000000)⟩, ⟨124, false, (862467927443/1000000000000)⟩, ⟨245, false, (67299825369/125000000000)⟩, ⟨239, false, (253961/500000)⟩, ⟨123, false, (345132999/781250000)⟩, ⟨235, false, (253961/500000)⟩, ⟨234, false, (215445020779/500000000000)⟩, ⟨58, false, (393746358137/500000000000)⟩, ⟨15, false, (117124227357/200000000000)⟩, ⟨14, false, (138063/200000)⟩, ⟨45, false, (303510717279/500000000000)⟩, ⟨38, false, (385473714229/687500000000)⟩, ⟨35, false, (848339/1000000)⟩, ⟨28, false, (182051047257/343750000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (887009203/1562500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (142411632181/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked68 : references state67 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28, 29, 31, 32, 33, 34, 36, 37, 38, 49, 51, 52, 55, 56, 58, 59, 60, 62, 63, 65, 67, 68, 69, 72, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138] = some kept68 := by decide +kernel

def steps68 : List Step := [⟨.polynomial 67, [96, 47, 10], ⟨24, true, (39453/100000)⟩⟩, ⟨.polynomial 68, [97, 5, 89], ⟨27, true, (307281/1000000)⟩⟩, ⟨.polynomial 125, [76, 7, 85], ⟨57, false, (342619/1000000)⟩⟩, ⟨.polynomial 70, [98, 19, 85], ⟨13, true, (160341/500000)⟩⟩, ⟨.polynomial 71, [99, 96, 35], ⟨38, true, (17667/50000)⟩⟩, ⟨.polynomial 72, [99, 18, 84], ⟨14, true, (212227/500000)⟩⟩, ⟨.polynomial 2, [36, 95, 89], ⟨235, true, (378667/1000000)⟩⟩, ⟨.polynomial 3, [13, 96, 27], ⟨245, true, (174721/500000)⟩⟩]
def state68 : List Endpoint := [⟨245, true, (174721/500000)⟩, ⟨235, true, (378667/1000000)⟩, ⟨14, true, (212227/500000)⟩, ⟨38, true, (17667/50000)⟩, ⟨13, true, (160341/500000)⟩, ⟨57, false, (342619/1000000)⟩, ⟨27, true, (307281/1000000)⟩, ⟨24, true, (39453/100000)⟩] ++ kept68
theorem checked68 : replayWithCorners facts clauses kept68 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 107, [70, 18, 95], ⟨469, false, (593183/1000000)⟩⟩, ⟨.polynomial 120, [99, 23, 36], ⟨125, true, (493261/1000000)⟩⟩, ⟨.polynomial 4, [100, 97, 36], ⟨259, true, (116207/250000)⟩⟩, ⟨.polynomial 74, [99, 98, 28], ⟨279, true, (93591/250000)⟩⟩, ⟨.polynomial 108, [55, 57, 27], ⟨349, true, (249021/500000)⟩⟩, ⟨.polynomial 75, [96, 16, 90], ⟨356, true, (44983/125000)⟩⟩, ⟨.polynomial 76, [97, 59, 33], ⟨359, true, (493509/1000000)⟩⟩, ⟨.polynomial 77, [94, 22, 57], ⟨148, true, (338107/1000000)⟩⟩]
def state69 : List Endpoint := [⟨148, true, (338107/1000000)⟩, ⟨359, true, (493509/1000000)⟩, ⟨356, true, (44983/125000)⟩, ⟨349, true, (249021/500000)⟩, ⟨279, true, (93591/250000)⟩, ⟨259, true, (116207/250000)⟩, ⟨125, true, (493261/1000000)⟩, ⟨469, false, (593183/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 78, [23, 31, 92], ⟨489, true, (310353/1000000)⟩⟩, ⟨.polynomial 126, [94, 66, 41], ⟨568, true, (182547/500000)⟩⟩, ⟨.polynomial 5, [20, 110, 113, 55, 91], ⟨56, true, (20933/100000)⟩⟩, ⟨.polynomial 79, [20, 106, 29, 69, 81], ⟨126, true, (1544/15625)⟩⟩, ⟨.polynomial 80, [26, 107, 20, 108, 71], ⟨246, true, (148093/1000000)⟩⟩, ⟨.polynomial 8, [23, 106, 16, 67, 61], ⟨358, true, (87117/500000)⟩⟩, ⟨.polynomial 13, [56, 5, 22, 107, 79], ⟨248, true, (77347/500000)⟩⟩, ⟨.polynomial 82, [29, 71, 23, 102, 86], ⟨479, true, (96177/1000000)⟩⟩]
def state70 : List Endpoint := [⟨479, true, (96177/1000000)⟩, ⟨248, true, (77347/500000)⟩, ⟨358, true, (87117/500000)⟩, ⟨246, true, (148093/1000000)⟩, ⟨126, true, (1544/15625)⟩, ⟨56, true, (20933/100000)⟩, ⟨568, true, (182547/500000)⟩, ⟨489, true, (310353/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 111, [3, 0, 24, 52, 15], ⟨247, true, (78693/500000)⟩⟩, ⟨.polynomial 83, [27, 103, 69, 10, 58], ⟨59, true, (103903/500000)⟩⟩, ⟨.polynomial 121, [18, 109, 115, 72, 93], ⟨457, true, (24873/250000)⟩⟩, ⟨.polynomial 15, [17, 110, 116, 111, 94], ⟨157, true, (97129/500000)⟩⟩, ⟨.polynomial 85, [117, 13, 17, 111, 95], ⟨579, true, (17547/100000)⟩⟩, ⟨.polynomial 16, [126, 77, 122, 30, 100], ⟨129, true, (110211/1000000)⟩⟩, ⟨.polynomial 17, [26, 108, 123, 114, 100], ⟨139, true, (141077/1000000)⟩⟩, ⟨.polynomial 127, [126, 13, 123, 17, 70], ⟨368, true, (169469/1000000)⟩⟩]
def state71 : List Endpoint := [⟨368, true, (169469/1000000)⟩, ⟨139, true, (141077/1000000)⟩, ⟨129, true, (110211/1000000)⟩, ⟨579, true, (17547/100000)⟩, ⟨157, true, (97129/500000)⟩, ⟨457, true, (24873/250000)⟩, ⟨59, true, (103903/500000)⟩, ⟨247, true, (78693/500000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 122, [30, 115, 37, 121, 86], ⟨57, true, (26/125)⟩⟩, ⟨.polynomial 122, [31, 116, 38, 122, 30], ⟨237, true, (48859/250000)⟩⟩, ⟨.polynomial 112, [123, 69, 59, 117, 88], ⟨578, true, (114381/1000000)⟩⟩, ⟨.polynomial 20, [35, 113, 5, 115, 95], ⟨149, true, (21407/200000)⟩⟩, ⟨.polynomial 86, [37, 128, 20, 132, 13, 52, 95], ⟨46, true, (153857/1000000)⟩⟩, ⟨.polynomial 87, [1, 133, 7, 0, 37, 53, 100], ⟨69, true, (142247/1000000)⟩⟩, ⟨.polynomial 128, [124, 130, 22, 133, 123, 54, 76], ⟨138, true, (308373/1000000)⟩⟩, ⟨.polynomial 88, [124, 1, 22, 134, 26, 131, 77], ⟨389, true, (281219/1000000)⟩⟩]
def state72 : List Endpoint := [⟨389, true, (281219/1000000)⟩, ⟨138, true, (308373/1000000)⟩, ⟨69, true, (142247/1000000)⟩, ⟨46, true, (153857/1000000)⟩, ⟨149, true, (21407/200000)⟩, ⟨578, true, (114381/1000000)⟩, ⟨237, true, (48859/250000)⟩, ⟨57, true, (26/125)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def kept73 : List Endpoint := [⟨389, true, (281219/1000000)⟩, ⟨138, true, (308373/1000000)⟩, ⟨69, true, (142247/1000000)⟩, ⟨46, true, (153857/1000000)⟩, ⟨149, true, (21407/200000)⟩, ⟨578, true, (114381/1000000)⟩, ⟨237, true, (48859/250000)⟩, ⟨57, true, (26/125)⟩, ⟨368, true, (169469/1000000)⟩, ⟨139, true, (141077/1000000)⟩, ⟨129, true, (110211/1000000)⟩, ⟨579, true, (17547/100000)⟩, ⟨157, true, (97129/500000)⟩, ⟨457, true, (24873/250000)⟩, ⟨59, true, (103903/500000)⟩, ⟨247, true, (78693/500000)⟩, ⟨479, true, (96177/1000000)⟩, ⟨248, true, (77347/500000)⟩, ⟨358, true, (87117/500000)⟩, ⟨246, true, (148093/1000000)⟩, ⟨126, true, (1544/15625)⟩, ⟨56, true, (20933/100000)⟩, ⟨489, true, (310353/1000000)⟩, ⟨356, true, (44983/125000)⟩, ⟨279, true, (93591/250000)⟩, ⟨259, true, (116207/250000)⟩, ⟨125, true, (493261/1000000)⟩, ⟨235, true, (378667/1000000)⟩, ⟨14, true, (212227/500000)⟩, ⟨38, true, (17667/50000)⟩, ⟨13, true, (160341/500000)⟩, ⟨24, true, (39453/100000)⟩, ⟨249, true, (711107/1000000)⟩, ⟨124, true, (711107/1000000)⟩, ⟨35, true, (721131/1000000)⟩, ⟨367, true, (21733/125000)⟩, ⟨67, true, (121281/1000000)⟩, ⟨37, true, (5159/12500)⟩, ⟨478, true, (121309/1000000)⟩, ⟨467, false, (4671/25000)⟩, ⟨369, false, (295927/1000000)⟩, ⟨468, true, (83119/500000)⟩, ⟨347, false, (350561/1000000)⟩, ⟨17, true, (119227/500000)⟩, ⟨179, true, (52469/500000)⟩, ⟨137, false, (114689/250000)⟩, ⟨78, false, (94071/250000)⟩, ⟨67, false, (218093/1000000)⟩, ⟨678, true, (19891/125000)⟩, ⟨156, true, (301503/1000000)⟩, ⟨169, true, (4251/40000)⟩, ⟨167, true, (7887/40000)⟩, ⟨234, true, (11201/62500)⟩, ⟨378, true, (34617/200000)⟩, ⟨239, true, (19297/62500)⟩, ⟨79, true, (59741/250000)⟩, ⟨178, true, (61899/500000)⟩, ⟨279, false, (545293/1000000)⟩, ⟨127, false, (148109/250000)⟩, ⟨37, false, (520651/1000000)⟩, ⟨237, false, (160961/500000)⟩, ⟨589, false, (289176486897/500000000000)⟩, ⟨359, false, (356809/500000)⟩, ⟨349, false, (787056351047/1000000000000)⟩, ⟨345, false, (53784332439/125000000000)⟩, ⟨128, false, (19240418647/25000000000)⟩, ⟨259, false, (356809/500000)⟩, ⟨258, false, (304116158583/500000000000)⟩, ⟨249, false, (13032545921/15625000000)⟩, ⟨124, false, (862467927443/1000000000000)⟩, ⟨245, false, (67299825369/125000000000)⟩, ⟨239, false, (253961/500000)⟩, ⟨123, false, (345132999/781250000)⟩, ⟨235, false, (253961/500000)⟩, ⟨234, false, (215445020779/500000000000)⟩, ⟨58, false, (393746358137/500000000000)⟩, ⟨15, false, (117124227357/200000000000)⟩, ⟨14, false, (138063/200000)⟩, ⟨45, false, (303510717279/500000000000)⟩, ⟨38, false, (385473714229/687500000000)⟩, ⟨35, false, (848339/1000000)⟩, ⟨28, false, (182051047257/343750000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (887009203/1562500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (142411632181/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked73 : references state72 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 26, 28, 29, 30, 33, 34, 35, 36, 39, 40, 41, 42, 43, 44, 45, 47, 48, 49, 51, 52, 53, 58, 61, 62, 63, 64, 67, 69, 72, 74, 75, 76, 81, 82, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138] = some kept73 := by decide +kernel

def steps73 : List Step := [⟨.polynomial 89, [87, 37, 18, 100, 91, 7, 46], ⟨345, true, (7859/40000)⟩⟩, ⟨.polynomial 90, [92, 56, 23, 38, 1, 101, 64], ⟨78, true, (22421/100000)⟩⟩, ⟨.polynomial 27, [90, 34, 52, 54, 11, 21, 71], ⟨369, true, (61493/500000)⟩⟩, ⟨.polynomial 129, [59, 30, 56, 29, 4, 98, 70], ⟨137, true, (264591/1000000)⟩⟩, ⟨.polynomial 114, [57, 29, 86, 31, 4, 99, 71], ⟨379, true, (116587/500000)⟩⟩, ⟨.polynomial 91, [58, 107, 3, 102, 34, 99, 64], ⟨268, true, (419/3125)⟩⟩, ⟨.polynomial 92, [90, 107, 105, 29, 20, 94, 46], ⟨15, true, (103813/500000)⟩⟩, ⟨.polynomial 123, [0, 2, 91, 44, 106, 96, 52], ⟨59, true, (208051/1000000)⟩⟩]
def state73 : List Endpoint := [⟨59, true, (208051/1000000)⟩, ⟨15, true, (103813/500000)⟩, ⟨268, true, (419/3125)⟩, ⟨379, true, (116587/500000)⟩, ⟨137, true, (264591/1000000)⟩, ⟨369, true, (61493/500000)⟩, ⟨78, true, (22421/100000)⟩, ⟨345, true, (7859/40000)⟩] ++ kept73
theorem checked73 : replayWithCorners facts clauses kept73 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 94, [42, 46, 26, 108, 37, 21, 83], ⟨347, true, (176303/1000000)⟩⟩, ⟨.polynomial 95, [61, 91, 41, 62, 63, 47, 72], ⟨278, true, (225147/1000000)⟩⟩, ⟨.polynomial 96, [43, 92, 14, 0, 20, 48, 78], ⟨178, true, (124209/1000000)⟩⟩, ⟨.polynomial 116, [42, 55, 39, 35, 114, 27, 80], ⟨79, true, (242613/1000000)⟩⟩, ⟨.polynomial 98, [114, 110, 6], ⟨28, true, (4001/12500)⟩⟩, ⟨.polynomial 99, [72, 113, 55], ⟨34, false, (194553/250000)⟩⟩, ⟨.polynomial 100, [94, 115, 37], ⟨56, false, (15819/40000)⟩⟩, ⟨.polynomial 44, [116, 113, 23], ⟨38, true, (355469/1000000)⟩⟩]
def state74 : List Endpoint := [⟨38, true, (355469/1000000)⟩, ⟨56, false, (15819/40000)⟩, ⟨34, false, (194553/250000)⟩, ⟨28, true, (4001/12500)⟩, ⟨79, true, (242613/1000000)⟩, ⟨178, true, (124209/1000000)⟩, ⟨278, true, (225147/1000000)⟩, ⟨347, true, (176303/1000000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 45, [117, 18, 13], ⟨39, true, (358233/1000000)⟩⟩, ⟨.polynomial 101, [117, 64, 56], ⟨46, false, (311933/1000000)⟩⟩, ⟨.polynomial 47, [118, 6, 34], ⟨49, true, (43179/100000)⟩⟩, ⟨.polynomial 48, [26, 17, 24], ⟨58, true, (546591/1000000)⟩⟩, ⟨.polynomial 49, [26, 115, 109], ⟨235, true, (95359/250000)⟩⟩, ⟨.polynomial 50, [118, 114, 18], ⟨239, true, (154493/500000)⟩⟩, ⟨.polynomial 51, [37, 117, 35], ⟨245, true, (174939/500000)⟩⟩, ⟨.polynomial 102, [42, 91, 116], ⟨469, false, (59299/100000)⟩⟩]
def state75 : List Endpoint := [⟨469, false, (59299/100000)⟩, ⟨245, true, (174939/500000)⟩, ⟨239, true, (154493/500000)⟩, ⟨235, true, (95359/250000)⟩, ⟨58, true, (546591/1000000)⟩, ⟨49, true, (43179/100000)⟩, ⟨46, false, (311933/1000000)⟩, ⟨39, true, (358233/1000000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 130, [120, 44, 73], ⟨125, true, (493319/1000000)⟩⟩, ⟨.polynomial 54, [45, 119, 76], ⟨127, true, (388991/1000000)⟩⟩, ⟨.polynomial 57, [115, 21, 37], ⟨359, true, (125411/250000)⟩⟩, ⟨.polynomial 58, [112, 65, 16], ⟨148, true, (169259/500000)⟩⟩, ⟨.polynomial 103, [66, 44, 110], ⟨489, true, (155243/500000)⟩⟩, ⟨.polynomial 119, [41, 34, 18], ⟨158, true, (27053/62500)⟩⟩, ⟨.polynomial 104, [113, 35, 78], ⟨568, true, (366509/1000000)⟩⟩, ⟨.polynomial 124, [36, 42, 113], ⟨589, true, (382851/1000000)⟩⟩]
def state76 : List Endpoint := [⟨589, true, (382851/1000000)⟩, ⟨568, true, (366509/1000000)⟩, ⟨158, true, (27053/62500)⟩, ⟨489, true, (155243/500000)⟩, ⟨148, true, (169259/500000)⟩, ⟨359, true, (125411/250000)⟩, ⟨127, true, (388991/1000000)⟩, ⟨125, true, (493319/1000000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 59, [16, 91], ⟨378, true, (87277/500000)⟩⟩, ⟨.polynomial 61, [12, 103], ⟨234, true, (11293/62500)⟩⟩, ⟨.polynomial 64, [33], ⟨135, false, (32141/40000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [116, 29, 133, 137, 16, 67, 6], ⟨469, true, (205773/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [117, 30, 134, 138, 79, 10, 25], ⟨167, true, (199629/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,8, false⟩, [117, 60, 58, 138, 21, 55], ⟨368, true, (169889/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 2,3, false⟩, [118, 127, 45, 75, 142, 17], ⟨237, true, (39153/200000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 1,9, true⟩, [98, 74, 75, 140, 138, 48, 83], ⟨169, true, (106331/1000000)⟩⟩]
def state77 : List Endpoint := [⟨169, true, (106331/1000000)⟩, ⟨237, true, (39153/200000)⟩, ⟨368, true, (169889/1000000)⟩, ⟨167, true, (199629/1000000)⟩, ⟨469, true, (205773/500000)⟩, ⟨135, false, (32141/40000)⟩, ⟨234, true, (11293/62500)⟩, ⟨378, true, (87277/500000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def kept78 : List Endpoint := [⟨169, true, (106331/1000000)⟩, ⟨237, true, (39153/200000)⟩, ⟨368, true, (169889/1000000)⟩, ⟨167, true, (199629/1000000)⟩, ⟨469, true, (205773/500000)⟩, ⟨135, false, (32141/40000)⟩, ⟨234, true, (11293/62500)⟩, ⟨378, true, (87277/500000)⟩, ⟨589, true, (382851/1000000)⟩, ⟨568, true, (366509/1000000)⟩, ⟨158, true, (27053/62500)⟩, ⟨148, true, (169259/500000)⟩, ⟨359, true, (125411/250000)⟩, ⟨127, true, (388991/1000000)⟩, ⟨125, true, (493319/1000000)⟩, ⟨469, false, (59299/100000)⟩, ⟨245, true, (174939/500000)⟩, ⟨239, true, (154493/500000)⟩, ⟨58, true, (546591/1000000)⟩, ⟨46, false, (311933/1000000)⟩, ⟨39, true, (358233/1000000)⟩, ⟨38, true, (355469/1000000)⟩, ⟨56, false, (15819/40000)⟩, ⟨34, false, (194553/250000)⟩, ⟨28, true, (4001/12500)⟩, ⟨79, true, (242613/1000000)⟩, ⟨178, true, (124209/1000000)⟩, ⟨278, true, (225147/1000000)⟩, ⟨347, true, (176303/1000000)⟩, ⟨59, true, (208051/1000000)⟩, ⟨15, true, (103813/500000)⟩, ⟨379, true, (116587/500000)⟩, ⟨137, true, (264591/1000000)⟩, ⟨369, true, (61493/500000)⟩, ⟨345, true, (7859/40000)⟩, ⟨69, true, (142247/1000000)⟩, ⟨46, true, (153857/1000000)⟩, ⟨149, true, (21407/200000)⟩, ⟨578, true, (114381/1000000)⟩, ⟨57, true, (26/125)⟩, ⟨139, true, (141077/1000000)⟩, ⟨129, true, (110211/1000000)⟩, ⟨457, true, (24873/250000)⟩, ⟨247, true, (78693/500000)⟩, ⟨248, true, (77347/500000)⟩, ⟨246, true, (148093/1000000)⟩, ⟨126, true, (1544/15625)⟩, ⟨356, true, (44983/125000)⟩, ⟨279, true, (93591/250000)⟩, ⟨259, true, (116207/250000)⟩, ⟨14, true, (212227/500000)⟩, ⟨13, true, (160341/500000)⟩, ⟨249, true, (711107/1000000)⟩, ⟨124, true, (711107/1000000)⟩, ⟨35, true, (721131/1000000)⟩, ⟨478, true, (121309/1000000)⟩, ⟨468, true, (83119/500000)⟩, ⟨279, false, (545293/1000000)⟩, ⟨127, false, (148109/250000)⟩, ⟨37, false, (520651/1000000)⟩, ⟨237, false, (160961/500000)⟩, ⟨589, false, (289176486897/500000000000)⟩, ⟨359, false, (356809/500000)⟩, ⟨349, false, (787056351047/1000000000000)⟩, ⟨345, false, (53784332439/125000000000)⟩, ⟨128, false, (19240418647/25000000000)⟩, ⟨259, false, (356809/500000)⟩, ⟨258, false, (304116158583/500000000000)⟩, ⟨249, false, (13032545921/15625000000)⟩, ⟨124, false, (862467927443/1000000000000)⟩, ⟨245, false, (67299825369/125000000000)⟩, ⟨239, false, (253961/500000)⟩, ⟨123, false, (345132999/781250000)⟩, ⟨235, false, (253961/500000)⟩, ⟨234, false, (215445020779/500000000000)⟩, ⟨58, false, (393746358137/500000000000)⟩, ⟨15, false, (117124227357/200000000000)⟩, ⟨14, false, (138063/200000)⟩, ⟨45, false, (303510717279/500000000000)⟩, ⟨38, false, (385473714229/687500000000)⟩, ⟨35, false, (848339/1000000)⟩, ⟨28, false, (182051047257/343750000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (887009203/1562500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (142411632181/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked78 : references state77 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 35, 36, 37, 39, 42, 43, 44, 45, 47, 49, 50, 53, 55, 57, 59, 60, 63, 64, 65, 68, 70, 72, 73, 74, 78, 81, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144] = some kept78 := by decide +kernel

def steps78 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [79, 2, 98, 101, 54, 18], ⟨56, true, (210273/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [80, 3, 99, 102, 101, 29, 56], ⟨467, true, (13939/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [81, 4, 100, 103, 32, 92, 12], ⟨156, true, (60941/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,9, false⟩, [82, 5, 101, 104, 32, 15, 11], ⟨569, true, (142871/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [82, 46, 43, 104, 102, 60, 13], ⟨678, true, (159999/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [78, 94, 100, 6, 107, 106, 27], ⟨67, false, (216597/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,8, true⟩, [79, 95, 101, 7, 30, 27, 81], ⟨78, false, (375423/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 2,4, true⟩, [80, 96, 102, 8, 13, 77], ⟨247, false, (61631/200000)⟩⟩]
def state78 : List Endpoint := [⟨247, false, (61631/200000)⟩, ⟨78, false, (375423/1000000)⟩, ⟨67, false, (216597/1000000)⟩, ⟨678, true, (159999/1000000)⟩, ⟨569, true, (142871/500000)⟩, ⟨156, true, (60941/200000)⟩, ⟨467, true, (13939/125000)⟩, ⟨56, true, (210273/1000000)⟩] ++ kept78
theorem checked78 : replayWithCorners facts clauses kept78 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 4,5, false⟩, [81, 97, 103, 9, 24, 42], ⟨457, true, (25009/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,1, false⟩, [82, 98, 104, 10, 23, 99], ⟨157, true, (48567/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,9, false⟩, [83, 99, 105, 11, 59, 22], ⟨579, true, (553/3125)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [84, 100, 106, 12, 52, 51, 95], ⟨179, true, (52477/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [84, 100, 58, 109, 60, 43, 0], ⟨679, true, (190349/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [84, 46, 106, 110, 116, 64, 112], ⟨16, true, (4209/31250)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [83, 99, 27, 57, 66, 51], ⟨479, true, (9621/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [83, 19, 108, 60, 68, 56], ⟨126, true, (12357/125000)⟩⟩]
def state79 : List Endpoint := [⟨126, true, (12357/125000)⟩, ⟨479, true, (9621/100000)⟩, ⟨16, true, (4209/31250)⟩, ⟨679, true, (190349/1000000)⟩, ⟨179, true, (52477/500000)⟩, ⟨579, true, (553/3125)⟩, ⟨157, true, (48567/250000)⟩, ⟨457, true, (25009/250000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [84, 1, 64, 59, 119, 66, 115], ⟨17, true, (241767/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 3,4, true⟩, [84, 55, 44, 112, 91, 81, 108], ⟨347, false, (350559/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,8, true⟩, [76, 21, 112, 2, 62, 29, 73], ⟨468, true, (33331/200000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,4, false⟩, [76, 6, 112, 113, 62, 71], ⟨246, true, (148121/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 3,9, true⟩, [77, 7, 113, 114, 91, 51], ⟨369, false, (147451/500000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 4,7, true⟩, [78, 8, 114, 115, 13, 6], ⟨467, false, (37327/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [27, 12, 54, 111, 113, 109, 33], ⟨478, true, (15177/125000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,4, false⟩, [38, 10, 8, 21, 3, 75], ⟨247, true, (31551/200000)⟩⟩]
def state80 : List Endpoint := [⟨247, true, (31551/200000)⟩, ⟨478, true, (15177/125000)⟩, ⟨467, false, (37327/200000)⟩, ⟨369, false, (147451/500000)⟩, ⟨246, true, (148121/1000000)⟩, ⟨468, true, (33331/200000)⟩, ⟨347, false, (350559/1000000)⟩, ⟨17, true, (241767/1000000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [85, 106, 13, 62, 78, 45, 44], ⟨37, true, (207407/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,6, false⟩, [86, 107, 14, 63, 24, 123, 60], ⟨67, true, (121597/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [87, 108, 15, 64, 73, 28, 59], ⟨367, true, (175427/1000000)⟩⟩, ⟨.polynomial 0, [1, 110], ⟨35, true, (721447/1000000)⟩⟩, ⟨.polynomial 65, [122, 26], ⟨124, true, (355681/500000)⟩⟩, ⟨.polynomial 66, [123, 27], ⟨249, true, (355681/500000)⟩⟩, ⟨.polynomial 67, [132, 66, 10], ⟨24, true, (197489/500000)⟩⟩, ⟨.polynomial 68, [133, 5, 125], ⟨27, true, (307597/1000000)⟩⟩]
def state81 : List Endpoint := [⟨27, true, (307597/1000000)⟩, ⟨24, true, (197489/500000)⟩, ⟨249, true, (355681/500000)⟩, ⟨124, true, (355681/500000)⟩, ⟨35, true, (721447/1000000)⟩, ⟨367, true, (175427/1000000)⟩, ⟨67, true, (121597/1000000)⟩, ⟨37, true, (207407/500000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def kept82 : List Endpoint := [⟨27, true, (307597/1000000)⟩, ⟨24, true, (197489/500000)⟩, ⟨249, true, (355681/500000)⟩, ⟨124, true, (355681/500000)⟩, ⟨35, true, (721447/1000000)⟩, ⟨367, true, (175427/1000000)⟩, ⟨67, true, (121597/1000000)⟩, ⟨37, true, (207407/500000)⟩, ⟨247, true, (31551/200000)⟩, ⟨478, true, (15177/125000)⟩, ⟨467, false, (37327/200000)⟩, ⟨369, false, (147451/500000)⟩, ⟨246, true, (148121/1000000)⟩, ⟨468, true, (33331/200000)⟩, ⟨347, false, (350559/1000000)⟩, ⟨17, true, (241767/1000000)⟩, ⟨126, true, (12357/125000)⟩, ⟨479, true, (9621/100000)⟩, ⟨16, true, (4209/31250)⟩, ⟨679, true, (190349/1000000)⟩, ⟨179, true, (52477/500000)⟩, ⟨579, true, (553/3125)⟩, ⟨457, true, (25009/250000)⟩, ⟨78, false, (375423/1000000)⟩, ⟨67, false, (216597/1000000)⟩, ⟨678, true, (159999/1000000)⟩, ⟨569, true, (142871/500000)⟩, ⟨156, true, (60941/200000)⟩, ⟨467, true, (13939/125000)⟩, ⟨169, true, (106331/1000000)⟩, ⟨237, true, (39153/200000)⟩, ⟨368, true, (169889/1000000)⟩, ⟨167, true, (199629/1000000)⟩, ⟨135, false, (32141/40000)⟩, ⟨234, true, (11293/62500)⟩, ⟨378, true, (87277/500000)⟩, ⟨239, true, (154493/500000)⟩, ⟨58, true, (546591/1000000)⟩, ⟨46, false, (311933/1000000)⟩, ⟨56, false, (15819/40000)⟩, ⟨34, false, (194553/250000)⟩, ⟨79, true, (242613/1000000)⟩, ⟨178, true, (124209/1000000)⟩, ⟨278, true, (225147/1000000)⟩, ⟨347, true, (176303/1000000)⟩, ⟨15, true, (103813/500000)⟩, ⟨379, true, (116587/500000)⟩, ⟨345, true, (7859/40000)⟩, ⟨149, true, (21407/200000)⟩, ⟨578, true, (114381/1000000)⟩, ⟨129, true, (110211/1000000)⟩, ⟨279, false, (545293/1000000)⟩, ⟨127, false, (148109/250000)⟩, ⟨37, false, (520651/1000000)⟩, ⟨237, false, (160961/500000)⟩, ⟨589, false, (289176486897/500000000000)⟩, ⟨359, false, (356809/500000)⟩, ⟨349, false, (787056351047/1000000000000)⟩, ⟨345, false, (53784332439/125000000000)⟩, ⟨128, false, (19240418647/25000000000)⟩, ⟨259, false, (356809/500000)⟩, ⟨258, false, (304116158583/500000000000)⟩, ⟨249, false, (13032545921/15625000000)⟩, ⟨124, false, (862467927443/1000000000000)⟩, ⟨245, false, (67299825369/125000000000)⟩, ⟨239, false, (253961/500000)⟩, ⟨123, false, (345132999/781250000)⟩, ⟨235, false, (253961/500000)⟩, ⟨234, false, (215445020779/500000000000)⟩, ⟨58, false, (393746358137/500000000000)⟩, ⟨15, false, (117124227357/200000000000)⟩, ⟨14, false, (138063/200000)⟩, ⟨45, false, (303510717279/500000000000)⟩, ⟨38, false, (385473714229/687500000000)⟩, ⟨35, false, (848339/1000000)⟩, ⟨28, false, (182051047257/343750000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (887009203/1562500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (142411632181/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked82 : references state81 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 25, 26, 27, 28, 29, 30, 32, 33, 34, 35, 37, 38, 39, 49, 50, 51, 54, 55, 57, 58, 59, 60, 62, 63, 66, 69, 70, 73, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136] = some kept82 := by decide +kernel

def steps82 : List Step := [⟨.polynomial 125, [74, 7, 83], ⟨57, false, (13621/40000)⟩⟩, ⟨.polynomial 70, [96, 19, 83], ⟨13, true, (20043/62500)⟩⟩, ⟨.polynomial 71, [97, 94, 33], ⟨38, true, (355889/1000000)⟩⟩, ⟨.polynomial 72, [97, 18, 82], ⟨14, true, (427767/1000000)⟩⟩, ⟨.polynomial 2, [34, 93, 87], ⟨235, true, (76353/200000)⟩⟩, ⟨.polynomial 3, [13, 94, 27], ⟨245, true, (350791/1000000)⟩⟩, ⟨.polynomial 107, [68, 18, 93], ⟨469, false, (296481/500000)⟩⟩, ⟨.polynomial 120, [97, 23, 34], ⟨125, true, (496561/1000000)⟩⟩]
def state82 : List Endpoint := [⟨125, true, (496561/1000000)⟩, ⟨469, false, (296481/500000)⟩, ⟨245, true, (350791/1000000)⟩, ⟨235, true, (76353/200000)⟩, ⟨14, true, (427767/1000000)⟩, ⟨38, true, (355889/1000000)⟩, ⟨13, true, (20043/62500)⟩, ⟨57, false, (13621/40000)⟩] ++ kept82
theorem checked82 : replayWithCorners facts clauses kept82 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 4, [98, 95, 34], ⟨259, true, (235871/500000)⟩⟩, ⟨.polynomial 74, [97, 96, 28], ⟨279, true, (376349/1000000)⟩⟩, ⟨.polynomial 108, [54, 56, 27], ⟨349, true, (505687/1000000)⟩⟩, ⟨.polynomial 75, [94, 16, 88], ⟨356, true, (361427/1000000)⟩⟩, ⟨.polynomial 76, [95, 58, 33], ⟨359, true, (251567/500000)⟩⟩, ⟨.polynomial 77, [92, 22, 55], ⟨148, true, (2709/8000)⟩⟩, ⟨.polynomial 78, [23, 31, 90], ⟨489, true, (155313/500000)⟩⟩, ⟨.polynomial 126, [92, 64, 40], ⟨568, true, (18369/50000)⟩⟩]
def state83 : List Endpoint := [⟨568, true, (18369/50000)⟩, ⟨489, true, (155313/500000)⟩, ⟨148, true, (2709/8000)⟩, ⟨359, true, (251567/500000)⟩, ⟨356, true, (361427/1000000)⟩, ⟨349, true, (505687/1000000)⟩, ⟨279, true, (376349/1000000)⟩, ⟨259, true, (235871/500000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 5, [20, 108, 111, 53, 89], ⟨56, true, (105163/500000)⟩⟩, ⟨.polynomial 79, [20, 104, 29, 67, 79], ⟨126, true, (12361/125000)⟩⟩, ⟨.polynomial 80, [26, 105, 20, 106, 69], ⟨246, true, (37057/250000)⟩⟩, ⟨.polynomial 8, [23, 104, 16, 66, 59], ⟨358, true, (176067/1000000)⟩⟩, ⟨.polynomial 13, [54, 5, 22, 105, 77], ⟨248, true, (155367/1000000)⟩⟩, ⟨.polynomial 82, [29, 69, 23, 100, 84], ⟨479, true, (24071/250000)⟩⟩, ⟨.polynomial 111, [3, 0, 24, 50, 15], ⟨247, true, (157847/1000000)⟩⟩, ⟨.polynomial 83, [27, 101, 68, 10, 56], ⟨59, true, (213507/1000000)⟩⟩]
def state84 : List Endpoint := [⟨59, true, (213507/1000000)⟩, ⟨247, true, (157847/1000000)⟩, ⟨479, true, (24071/250000)⟩, ⟨248, true, (155367/1000000)⟩, ⟨358, true, (176067/1000000)⟩, ⟨246, true, (37057/250000)⟩, ⟨126, true, (12361/125000)⟩, ⟨56, true, (105163/500000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.polynomial 121, [18, 107, 113, 71, 91], ⟨457, true, (100203/1000000)⟩⟩, ⟨.polynomial 15, [17, 108, 114, 109, 92], ⟨157, true, (97431/500000)⟩⟩, ⟨.polynomial 85, [115, 13, 17, 109, 93], ⟨579, true, (89249/500000)⟩⟩, ⟨.polynomial 16, [124, 75, 120, 30, 98], ⟨129, true, (22051/200000)⟩⟩, ⟨.polynomial 17, [26, 106, 121, 112, 98], ⟨139, true, (70539/500000)⟩⟩, ⟨.polynomial 127, [124, 13, 121, 17, 68], ⟨368, true, (85693/500000)⟩⟩, ⟨.polynomial 122, [30, 113, 37, 119, 84], ⟨57, true, (208697/1000000)⟩⟩, ⟨.polynomial 122, [31, 114, 38, 120, 30], ⟨237, true, (12331/62500)⟩⟩]
def state85 : List Endpoint := [⟨237, true, (12331/62500)⟩, ⟨57, true, (208697/1000000)⟩, ⟨368, true, (85693/500000)⟩, ⟨139, true, (70539/500000)⟩, ⟨129, true, (22051/200000)⟩, ⟨579, true, (89249/500000)⟩, ⟨157, true, (97431/500000)⟩, ⟨457, true, (100203/1000000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.polynomial 131, [39, 41, 126, 67, 55], ⟨347, true, (44349/250000)⟩⟩, ⟨.polynomial 112, [122, 68, 76, 116, 87], ⟨578, true, (115469/1000000)⟩⟩, ⟨.polynomial 20, [36, 112, 6, 114, 94], ⟨149, true, (53537/500000)⟩⟩, ⟨.polynomial 86, [38, 127, 21, 131, 14, 53, 94], ⟨46, true, (15407/100000)⟩⟩, ⟨.polynomial 87, [1, 132, 8, 0, 38, 54, 99], ⟨69, true, (35583/250000)⟩⟩, ⟨.polynomial 128, [123, 129, 23, 132, 122, 55, 75], ⟨138, true, (77737/250000)⟩⟩, ⟨.polynomial 88, [123, 1, 23, 133, 27, 130, 76], ⟨389, true, (285811/1000000)⟩⟩, ⟨.polynomial 89, [120, 46, 19, 133, 124, 8, 62], ⟨345, true, (198071/1000000)⟩⟩]
def state86 : List Endpoint := [⟨345, true, (198071/1000000)⟩, ⟨389, true, (285811/1000000)⟩, ⟨138, true, (77737/250000)⟩, ⟨69, true, (35583/250000)⟩, ⟨46, true, (15407/100000)⟩, ⟨149, true, (53537/500000)⟩, ⟨578, true, (115469/1000000)⟩, ⟨347, true, (44349/250000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def kept87 : List Endpoint := [⟨345, true, (198071/1000000)⟩, ⟨389, true, (285811/1000000)⟩, ⟨138, true, (77737/250000)⟩, ⟨69, true, (35583/250000)⟩, ⟨46, true, (15407/100000)⟩, ⟨149, true, (53537/500000)⟩, ⟨578, true, (115469/1000000)⟩, ⟨347, true, (44349/250000)⟩, ⟨237, true, (12331/62500)⟩, ⟨57, true, (208697/1000000)⟩, ⟨368, true, (85693/500000)⟩, ⟨139, true, (70539/500000)⟩, ⟨129, true, (22051/200000)⟩, ⟨579, true, (89249/500000)⟩, ⟨157, true, (97431/500000)⟩, ⟨457, true, (100203/1000000)⟩, ⟨59, true, (213507/1000000)⟩, ⟨247, true, (157847/1000000)⟩, ⟨248, true, (155367/1000000)⟩, ⟨358, true, (176067/1000000)⟩, ⟨246, true, (37057/250000)⟩, ⟨126, true, (12361/125000)⟩, ⟨56, true, (105163/500000)⟩, ⟨489, true, (155313/500000)⟩, ⟨359, true, (251567/500000)⟩, ⟨356, true, (361427/1000000)⟩, ⟨279, true, (376349/1000000)⟩, ⟨259, true, (235871/500000)⟩, ⟨125, true, (496561/1000000)⟩, ⟨235, true, (76353/200000)⟩, ⟨14, true, (427767/1000000)⟩, ⟨38, true, (355889/1000000)⟩, ⟨13, true, (20043/62500)⟩, ⟨24, true, (197489/500000)⟩, ⟨249, true, (355681/500000)⟩, ⟨124, true, (355681/500000)⟩, ⟨35, true, (721447/1000000)⟩, ⟨367, true, (175427/1000000)⟩, ⟨67, true, (121597/1000000)⟩, ⟨37, true, (207407/500000)⟩, ⟨478, true, (15177/125000)⟩, ⟨467, false, (37327/200000)⟩, ⟨369, false, (147451/500000)⟩, ⟨468, true, (33331/200000)⟩, ⟨347, false, (350559/1000000)⟩, ⟨17, true, (241767/1000000)⟩, ⟨179, true, (52477/500000)⟩, ⟨67, false, (216597/1000000)⟩, ⟨678, true, (159999/1000000)⟩, ⟨156, true, (60941/200000)⟩, ⟨169, true, (106331/1000000)⟩, ⟨167, true, (199629/1000000)⟩, ⟨135, false, (32141/40000)⟩, ⟨234, true, (11293/62500)⟩, ⟨378, true, (87277/500000)⟩, ⟨239, true, (154493/500000)⟩, ⟨79, true, (242613/1000000)⟩, ⟨178, true, (124209/1000000)⟩, ⟨279, false, (545293/1000000)⟩, ⟨127, false, (148109/250000)⟩, ⟨37, false, (520651/1000000)⟩, ⟨237, false, (160961/500000)⟩, ⟨589, false, (289176486897/500000000000)⟩, ⟨359, false, (356809/500000)⟩, ⟨349, false, (787056351047/1000000000000)⟩, ⟨345, false, (53784332439/125000000000)⟩, ⟨128, false, (19240418647/25000000000)⟩, ⟨259, false, (356809/500000)⟩, ⟨258, false, (304116158583/500000000000)⟩, ⟨249, false, (13032545921/15625000000)⟩, ⟨124, false, (862467927443/1000000000000)⟩, ⟨245, false, (67299825369/125000000000)⟩, ⟨239, false, (253961/500000)⟩, ⟨123, false, (345132999/781250000)⟩, ⟨235, false, (253961/500000)⟩, ⟨234, false, (215445020779/500000000000)⟩, ⟨58, false, (393746358137/500000000000)⟩, ⟨15, false, (117124227357/200000000000)⟩, ⟨14, false, (138063/200000)⟩, ⟨45, false, (303510717279/500000000000)⟩, ⟨38, false, (385473714229/687500000000)⟩, ⟨35, false, (848339/1000000)⟩, ⟨28, false, (182051047257/343750000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (887009203/1562500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (142411632181/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked87 : references state86 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 25, 27, 28, 30, 31, 32, 35, 36, 37, 38, 41, 42, 43, 44, 45, 46, 47, 49, 50, 51, 53, 54, 55, 60, 64, 65, 67, 69, 72, 73, 74, 75, 76, 81, 82, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138] = some kept87 := by decide +kernel

def steps87 : List Step := [⟨.polynomial 90, [92, 56, 23, 39, 1, 101, 64], ⟨78, true, (226153/1000000)⟩⟩, ⟨.polynomial 27, [90, 35, 51, 54, 12, 21, 71], ⟨369, true, (123229/1000000)⟩⟩, ⟨.polynomial 129, [59, 31, 56, 30, 4, 98, 70], ⟨137, true, (268011/1000000)⟩⟩, ⟨.polynomial 114, [57, 30, 86, 32, 4, 99, 71], ⟨379, true, (14841/62500)⟩⟩, ⟨.polynomial 91, [58, 107, 3, 102, 35, 99, 64], ⟨268, true, (27029/200000)⟩⟩, ⟨.polynomial 132, [91, 29, 51, 5, 10, 95, 57], ⟨479, true, (6031/62500)⟩⟩, ⟨.polynomial 92, [91, 108, 106, 31, 22, 95, 48], ⟨15, true, (105319/500000)⟩⟩, ⟨.polynomial 95, [60, 90, 41, 61, 62, 47, 71], ⟨278, true, (113391/500000)⟩⟩]
def state87 : List Endpoint := [⟨278, true, (113391/500000)⟩, ⟨15, true, (105319/500000)⟩, ⟨479, true, (6031/62500)⟩, ⟨268, true, (27029/200000)⟩, ⟨379, true, (14841/62500)⟩, ⟨137, true, (268011/1000000)⟩, ⟨369, true, (123229/1000000)⟩, ⟨78, true, (226153/1000000)⟩] ++ kept87
theorem checked87 : replayWithCorners facts clauses kept87 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.polynomial 96, [43, 91, 13, 0, 20, 48, 77], ⟨178, true, (124479/1000000)⟩⟩, ⟨.polynomial 116, [42, 55, 39, 35, 113, 3, 79], ⟨79, true, (245131/1000000)⟩⟩, ⟨.polynomial 98, [113, 109, 5], ⟨28, true, (64229/200000)⟩⟩, ⟨.polynomial 99, [71, 112, 55], ⟨34, false, (77821/100000)⟩⟩, ⟨.polynomial 100, [93, 114, 37], ⟨56, false, (49239/125000)⟩⟩, ⟨.polynomial 44, [115, 112, 23], ⟨38, true, (178693/500000)⟩⟩, ⟨.polynomial 45, [116, 17, 12], ⟨39, true, (358561/1000000)⟩⟩, ⟨.polynomial 101, [116, 62, 56], ⟨46, false, (38779/125000)⟩⟩]
def state88 : List Endpoint := [⟨46, false, (38779/125000)⟩, ⟨39, true, (358561/1000000)⟩, ⟨38, true, (178693/500000)⟩, ⟨56, false, (49239/125000)⟩, ⟨34, false, (77821/100000)⟩, ⟨28, true, (64229/200000)⟩, ⟨79, true, (245131/1000000)⟩, ⟨178, true, (124479/1000000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.polynomial 47, [117, 6, 10], ⟨49, true, (434627/1000000)⟩⟩, ⟨.polynomial 48, [26, 16, 23], ⟨58, true, (550319/1000000)⟩⟩, ⟨.polynomial 49, [26, 114, 108], ⟨235, true, (5989/15625)⟩⟩, ⟨.polynomial 50, [117, 113, 17], ⟨239, true, (309229/1000000)⟩⟩, ⟨.polynomial 51, [37, 116, 35], ⟨245, true, (7021/20000)⟩⟩, ⟨.polynomial 102, [41, 90, 115], ⟨469, false, (118571/200000)⟩⟩, ⟨.polynomial 130, [119, 43, 71], ⟨125, true, (496593/1000000)⟩⟩, ⟨.polynomial 54, [44, 118, 74], ⟨127, true, (391517/1000000)⟩⟩]
def state89 : List Endpoint := [⟨127, true, (391517/1000000)⟩, ⟨125, true, (496593/1000000)⟩, ⟨469, false, (118571/200000)⟩, ⟨245, true, (7021/20000)⟩, ⟨239, true, (309229/1000000)⟩, ⟨235, true, (5989/15625)⟩, ⟨58, true, (550319/1000000)⟩, ⟨49, true, (434627/1000000)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.polynomial 57, [114, 20, 37], ⟨359, true, (254477/500000)⟩⟩, ⟨.polynomial 58, [111, 65, 16], ⟨148, true, (67779/200000)⟩⟩, ⟨.polynomial 103, [66, 20, 109], ⟨489, true, (4858/15625)⟩⟩, ⟨.polynomial 119, [41, 33, 18], ⟨158, true, (43481/100000)⟩⟩, ⟨.polynomial 104, [112, 34, 76], ⟨568, true, (92117/250000)⟩⟩, ⟨.polynomial 124, [35, 42, 112], ⟨589, true, (386967/1000000)⟩⟩, ⟨.polynomial 59, [16, 90], ⟨378, true, (21937/125000)⟩⟩, ⟨.polynomial 61, [12, 102], ⟨234, true, (181569/1000000)⟩⟩]
def state90 : List Endpoint := [⟨234, true, (181569/1000000)⟩, ⟨378, true, (21937/125000)⟩, ⟨589, true, (386967/1000000)⟩, ⟨568, true, (92117/250000)⟩, ⟨158, true, (43481/100000)⟩, ⟨489, true, (4858/15625)⟩, ⟨148, true, (67779/200000)⟩, ⟨359, true, (254477/500000)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.polynomial 64, [32], ⟨135, false, (801929/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [115, 28, 132, 136, 16, 67, 6], ⟨469, true, (206401/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [116, 29, 133, 137, 79, 10, 25], ⟨167, true, (201301/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,8, false⟩, [116, 60, 57, 137, 21, 54], ⟨368, true, (85781/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 2,3, false⟩, [117, 126, 45, 75, 141, 17], ⟨237, true, (12351/62500)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 1,9, true⟩, [97, 74, 75, 139, 137, 48, 83], ⟨169, true, (106363/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [118, 2, 137, 140, 74, 20], ⟨56, true, (3296/15625)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [119, 3, 138, 141, 140, 46, 79], ⟨467, true, (111711/1000000)⟩⟩]
def state91 : List Endpoint := [⟨467, true, (111711/1000000)⟩, ⟨56, true, (3296/15625)⟩, ⟨169, true, (106363/1000000)⟩, ⟨237, true, (12351/62500)⟩, ⟨368, true, (85781/500000)⟩, ⟨167, true, (201301/1000000)⟩, ⟨469, true, (206401/500000)⟩, ⟨135, false, (801929/1000000)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def kept92 : List Endpoint := [⟨467, true, (111711/1000000)⟩, ⟨56, true, (3296/15625)⟩, ⟨169, true, (106363/1000000)⟩, ⟨237, true, (12351/62500)⟩, ⟨368, true, (85781/500000)⟩, ⟨167, true, (201301/1000000)⟩, ⟨469, true, (206401/500000)⟩, ⟨135, false, (801929/1000000)⟩, ⟨234, true, (181569/1000000)⟩, ⟨378, true, (21937/125000)⟩, ⟨589, true, (386967/1000000)⟩, ⟨568, true, (92117/250000)⟩, ⟨158, true, (43481/100000)⟩, ⟨148, true, (67779/200000)⟩, ⟨359, true, (254477/500000)⟩, ⟨125, true, (496593/1000000)⟩, ⟨469, false, (118571/200000)⟩, ⟨245, true, (7021/20000)⟩, ⟨239, true, (309229/1000000)⟩, ⟨58, true, (550319/1000000)⟩, ⟨46, false, (38779/125000)⟩, ⟨39, true, (358561/1000000)⟩, ⟨38, true, (178693/500000)⟩, ⟨56, false, (49239/125000)⟩, ⟨34, false, (77821/100000)⟩, ⟨28, true, (64229/200000)⟩, ⟨79, true, (245131/1000000)⟩, ⟨178, true, (124479/1000000)⟩, ⟨278, true, (113391/500000)⟩, ⟨15, true, (105319/500000)⟩, ⟨479, true, (6031/62500)⟩, ⟨379, true, (14841/62500)⟩, ⟨137, true, (268011/1000000)⟩, ⟨369, true, (123229/1000000)⟩, ⟨345, true, (198071/1000000)⟩, ⟨69, true, (35583/250000)⟩, ⟨46, true, (15407/100000)⟩, ⟨149, true, (53537/500000)⟩, ⟨578, true, (115469/1000000)⟩, ⟨57, true, (208697/1000000)⟩, ⟨139, true, (70539/500000)⟩, ⟨129, true, (22051/200000)⟩, ⟨457, true, (100203/1000000)⟩, ⟨59, true, (213507/1000000)⟩, ⟨247, true, (157847/1000000)⟩, ⟨248, true, (155367/1000000)⟩, ⟨246, true, (37057/250000)⟩, ⟨126, true, (12361/125000)⟩, ⟨356, true, (361427/1000000)⟩, ⟨279, true, (376349/1000000)⟩, ⟨259, true, (235871/500000)⟩, ⟨14, true, (427767/1000000)⟩, ⟨13, true, (20043/62500)⟩, ⟨249, true, (355681/500000)⟩, ⟨124, true, (355681/500000)⟩, ⟨35, true, (721447/1000000)⟩, ⟨478, true, (15177/125000)⟩, ⟨468, true, (33331/200000)⟩, ⟨279, false, (545293/1000000)⟩, ⟨127, false, (148109/250000)⟩, ⟨37, false, (520651/1000000)⟩, ⟨237, false, (160961/500000)⟩, ⟨589, false, (289176486897/500000000000)⟩, ⟨359, false, (356809/500000)⟩, ⟨349, false, (787056351047/1000000000000)⟩, ⟨345, false, (53784332439/125000000000)⟩, ⟨128, false, (19240418647/25000000000)⟩, ⟨259, false, (356809/500000)⟩, ⟨258, false, (304116158583/500000000000)⟩, ⟨249, false, (13032545921/15625000000)⟩, ⟨124, false, (862467927443/1000000000000)⟩, ⟨245, false, (67299825369/125000000000)⟩, ⟨239, false, (253961/500000)⟩, ⟨123, false, (345132999/781250000)⟩, ⟨235, false, (253961/500000)⟩, ⟨234, false, (215445020779/500000000000)⟩, ⟨58, false, (393746358137/500000000000)⟩, ⟨15, false, (117124227357/200000000000)⟩, ⟨14, false, (138063/200000)⟩, ⟨45, false, (303510717279/500000000000)⟩, ⟨38, false, (385473714229/687500000000)⟩, ⟨35, false, (848339/1000000)⟩, ⟨28, false, (182051047257/343750000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (887009203/1562500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (142411632181/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked92 : references state91 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 17, 18, 19, 20, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 36, 37, 38, 40, 43, 44, 45, 46, 49, 51, 52, 55, 56, 57, 58, 60, 61, 65, 66, 67, 70, 72, 74, 75, 76, 80, 83, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145] = some kept92 := by decide +kernel

def steps92 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [80, 4, 99, 102, 29, 91, 12], ⟨156, true, (307043/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,9, false⟩, [81, 5, 100, 103, 44, 15, 11], ⟨569, true, (291283/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [81, 44, 41, 103, 101, 59, 13], ⟨678, true, (80263/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,8, true⟩, [77, 93, 99, 6, 28, 25, 79], ⟨78, false, (374877/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 4,5, false⟩, [78, 94, 100, 7, 21, 38], ⟨457, true, (100543/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,1, false⟩, [79, 95, 101, 8, 20, 96], ⟨157, true, (48717/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,9, false⟩, [80, 96, 102, 9, 56, 20], ⟨579, true, (44891/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [81, 97, 103, 10, 48, 47, 92], ⟨179, true, (52481/500000)⟩⟩]
def state92 : List Endpoint := [⟨179, true, (52481/500000)⟩, ⟨579, true, (44891/250000)⟩, ⟨157, true, (48717/250000)⟩, ⟨457, true, (100543/1000000)⟩, ⟨78, false, (374877/1000000)⟩, ⟨678, true, (80263/500000)⟩, ⟨569, true, (291283/1000000)⟩, ⟨156, true, (307043/1000000)⟩] ++ kept92
theorem checked92 : replayWithCorners facts clauses kept92 steps92 = some state92 := by
  decide +kernel

def steps93 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [81, 97, 55, 106, 57, 39, 0], ⟨679, true, (191751/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [81, 42, 103, 107, 113, 61, 109], ⟨16, true, (134689/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [79, 16, 104, 56, 64, 51], ⟨126, true, (9891/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [80, 41, 60, 55, 115, 62, 111], ⟨17, true, (244051/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 3,4, true⟩, [80, 50, 40, 108, 87, 77, 104], ⟨347, false, (350557/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,8, true⟩, [72, 18, 108, 2, 58, 26, 69], ⟨468, true, (167091/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,4, false⟩, [72, 5, 108, 109, 58, 67], ⟨246, true, (37061/250000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 3,9, true⟩, [73, 6, 109, 110, 87, 46], ⟨369, false, (73543/250000)⟩⟩]
def state93 : List Endpoint := [⟨369, false, (73543/250000)⟩, ⟨246, true, (37061/250000)⟩, ⟨468, true, (167091/1000000)⟩, ⟨347, false, (350557/1000000)⟩, ⟨17, true, (244051/1000000)⟩, ⟨126, true, (9891/100000)⟩, ⟨16, true, (134689/1000000)⟩, ⟨679, true, (191751/1000000)⟩] ++ state92
theorem checked93 : replayWithCorners facts clauses state92 steps93 = some state93 := by
  decide +kernel

def steps94 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [23, 10, 48, 106, 108, 104, 29], ⟨478, true, (30379/250000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,4, false⟩, [33, 8, 47, 17, 2, 70], ⟨247, true, (15817/100000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [80, 101, 11, 56, 73, 40, 39], ⟨37, true, (208081/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,6, false⟩, [81, 102, 12, 57, 20, 118, 54], ⟨67, true, (60907/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [82, 103, 13, 58, 68, 24, 53], ⟨367, true, (176537/1000000)⟩⟩, ⟨.polynomial 0, [1, 105], ⟨35, true, (11276/15625)⟩⟩, ⟨.polynomial 65, [117, 22], ⟨124, true, (711561/1000000)⟩⟩, ⟨.polynomial 66, [118, 23], ⟨249, true, (711561/1000000)⟩⟩]
def state94 : List Endpoint := [⟨249, true, (711561/1000000)⟩, ⟨124, true, (711561/1000000)⟩, ⟨35, true, (11276/15625)⟩, ⟨367, true, (176537/1000000)⟩, ⟨67, true, (60907/500000)⟩, ⟨37, true, (208081/500000)⟩, ⟨247, true, (15817/100000)⟩, ⟨478, true, (30379/250000)⟩] ++ state93
theorem checked94 : replayWithCorners facts clauses state93 steps94 = some state94 := by
  decide +kernel

def kept95 : List Endpoint := [⟨249, true, (711561/1000000)⟩, ⟨124, true, (711561/1000000)⟩, ⟨35, true, (11276/15625)⟩, ⟨367, true, (176537/1000000)⟩, ⟨67, true, (60907/500000)⟩, ⟨37, true, (208081/500000)⟩, ⟨247, true, (15817/100000)⟩, ⟨478, true, (30379/250000)⟩, ⟨369, false, (73543/250000)⟩, ⟨246, true, (37061/250000)⟩, ⟨468, true, (167091/1000000)⟩, ⟨347, false, (350557/1000000)⟩, ⟨17, true, (244051/1000000)⟩, ⟨126, true, (9891/100000)⟩, ⟨16, true, (134689/1000000)⟩, ⟨679, true, (191751/1000000)⟩, ⟨179, true, (52481/500000)⟩, ⟨579, true, (44891/250000)⟩, ⟨457, true, (100543/1000000)⟩, ⟨78, false, (374877/1000000)⟩, ⟨678, true, (80263/500000)⟩, ⟨569, true, (291283/1000000)⟩, ⟨156, true, (307043/1000000)⟩, ⟨467, true, (111711/1000000)⟩, ⟨169, true, (106363/1000000)⟩, ⟨237, true, (12351/62500)⟩, ⟨368, true, (85781/500000)⟩, ⟨167, true, (201301/1000000)⟩, ⟨135, false, (801929/1000000)⟩, ⟨234, true, (181569/1000000)⟩, ⟨378, true, (21937/125000)⟩, ⟨239, true, (309229/1000000)⟩, ⟨58, true, (550319/1000000)⟩, ⟨46, false, (38779/125000)⟩, ⟨39, true, (358561/1000000)⟩, ⟨56, false, (49239/125000)⟩, ⟨34, false, (77821/100000)⟩, ⟨79, true, (245131/1000000)⟩, ⟨178, true, (124479/1000000)⟩, ⟨278, true, (113391/500000)⟩, ⟨15, true, (105319/500000)⟩, ⟨479, true, (6031/62500)⟩, ⟨379, true, (14841/62500)⟩, ⟨345, true, (198071/1000000)⟩, ⟨46, true, (15407/100000)⟩, ⟨149, true, (53537/500000)⟩, ⟨578, true, (115469/1000000)⟩, ⟨129, true, (22051/200000)⟩, ⟨279, false, (545293/1000000)⟩, ⟨127, false, (148109/250000)⟩, ⟨37, false, (520651/1000000)⟩, ⟨237, false, (160961/500000)⟩, ⟨589, false, (289176486897/500000000000)⟩, ⟨359, false, (356809/500000)⟩, ⟨349, false, (787056351047/1000000000000)⟩, ⟨345, false, (53784332439/125000000000)⟩, ⟨128, false, (19240418647/25000000000)⟩, ⟨259, false, (356809/500000)⟩, ⟨258, false, (304116158583/500000000000)⟩, ⟨249, false, (13032545921/15625000000)⟩, ⟨124, false, (862467927443/1000000000000)⟩, ⟨245, false, (67299825369/125000000000)⟩, ⟨123, false, (345132999/781250000)⟩, ⟨235, false, (253961/500000)⟩, ⟨234, false, (215445020779/500000000000)⟩, ⟨58, false, (393746358137/500000000000)⟩, ⟨15, false, (117124227357/200000000000)⟩, ⟨14, false, (138063/200000)⟩, ⟨45, false, (303510717279/500000000000)⟩, ⟨38, false, (385473714229/687500000000)⟩, ⟨35, false, (848339/1000000)⟩, ⟨28, false, (182051047257/343750000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (887009203/1562500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (142411632181/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked95 : references state94 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 26, 27, 28, 29, 31, 32, 33, 42, 43, 44, 45, 47, 48, 50, 51, 52, 53, 54, 55, 58, 60, 61, 62, 65, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept95 := by decide +kernel

def steps95 : List Step := [⟨.polynomial 67, [92, 44, 9], ⟨24, true, (197657/500000)⟩⟩, ⟨.polynomial 68, [93, 5, 85], ⟨27, true, (153907/500000)⟩⟩, ⟨.polynomial 125, [72, 7, 81], ⟨57, false, (339177/1000000)⟩⟩, ⟨.polynomial 70, [94, 17, 81], ⟨13, true, (320689/1000000)⟩⟩, ⟨.polynomial 71, [95, 92, 30], ⟨38, true, (178781/500000)⟩⟩, ⟨.polynomial 72, [95, 17, 80], ⟨14, true, (430051/1000000)⟩⟩, ⟨.polynomial 2, [31, 91, 85], ⟨235, true, (5994/15625)⟩⟩, ⟨.polynomial 3, [13, 92, 25], ⟨245, true, (351713/1000000)⟩⟩]
def state95 : List Endpoint := [⟨245, true, (351713/1000000)⟩, ⟨235, true, (5994/15625)⟩, ⟨14, true, (430051/1000000)⟩, ⟨38, true, (178781/500000)⟩, ⟨13, true, (320689/1000000)⟩, ⟨57, false, (339177/1000000)⟩, ⟨27, true, (153907/500000)⟩, ⟨24, true, (197657/500000)⟩] ++ kept95
theorem checked95 : replayWithCorners facts clauses kept95 steps95 = some state95 := by
  decide +kernel

def steps96 : List Step := [⟨.polynomial 107, [67, 17, 91], ⟨469, false, (592839/1000000)⟩⟩, ⟨.polynomial 120, [95, 22, 31], ⟨125, true, (498953/1000000)⟩⟩, ⟨.polynomial 4, [96, 93, 31], ⟨259, true, (477283/1000000)⟩⟩, ⟨.polynomial 74, [95, 94, 26], ⟨279, true, (377751/1000000)⟩⟩, ⟨.polynomial 75, [91, 15, 85], ⟨356, true, (362537/1000000)⟩⟩, ⟨.polynomial 76, [92, 55, 30], ⟨359, true, (25501/50000)⟩⟩, ⟨.polynomial 77, [89, 21, 52], ⟨148, true, (67799/200000)⟩⟩, ⟨.polynomial 78, [22, 56, 87], ⟨489, true, (77753/250000)⟩⟩]
def state96 : List Endpoint := [⟨489, true, (77753/250000)⟩, ⟨148, true, (67799/200000)⟩, ⟨359, true, (25501/50000)⟩, ⟨356, true, (362537/1000000)⟩, ⟨279, true, (377751/1000000)⟩, ⟨259, true, (477283/1000000)⟩, ⟨125, true, (498953/1000000)⟩, ⟨469, false, (592839/1000000)⟩] ++ state95
theorem checked96 : replayWithCorners facts clauses state95 steps96 = some state96 := by
  decide +kernel

def steps97 : List Step := [⟨.polynomial 126, [89, 62, 36], ⟨568, true, (73799/200000)⟩⟩, ⟨.polynomial 5, [19, 105, 108, 49, 86], ⟨56, true, (10549/50000)⟩⟩, ⟨.polynomial 79, [19, 101, 27, 65, 77], ⟨126, true, (49467/500000)⟩⟩, ⟨.polynomial 80, [25, 102, 19, 103, 67], ⟨246, true, (148333/1000000)⟩⟩, ⟨.polynomial 8, [22, 101, 15, 63, 56], ⟨358, true, (177249/1000000)⟩⟩, ⟨.polynomial 133, [16, 7, 55, 0, 91], ⟨389, true, (144941/500000)⟩⟩, ⟨.polynomial 13, [51, 6, 22, 103, 76], ⟨248, true, (155827/1000000)⟩⟩, ⟨.polynomial 111, [3, 64, 23, 46, 14], ⟨247, true, (79113/500000)⟩⟩]
def state97 : List Endpoint := [⟨247, true, (79113/500000)⟩, ⟨248, true, (155827/1000000)⟩, ⟨389, true, (144941/500000)⟩, ⟨358, true, (177249/1000000)⟩, ⟨246, true, (148333/1000000)⟩, ⟨126, true, (49467/500000)⟩, ⟨56, true, (10549/50000)⟩, ⟨568, true, (73799/200000)⟩] ++ state96
theorem checked97 : replayWithCorners facts clauses state96 steps97 = some state97 := by
  decide +kernel

def steps98 : List Step := [⟨.polynomial 83, [26, 98, 64, 10, 52], ⟨59, true, (43531/200000)⟩⟩, ⟨.polynomial 121, [17, 104, 110, 68, 88], ⟨457, true, (12583/125000)⟩⟩, ⟨.polynomial 85, [111, 12, 15, 105, 89], ⟨579, true, (90387/500000)⟩⟩, ⟨.polynomial 16, [120, 72, 116, 28, 94], ⟨129, true, (110287/1000000)⟩⟩, ⟨.polynomial 17, [24, 102, 117, 108, 94], ⟨139, true, (141079/1000000)⟩⟩, ⟨.polynomial 127, [120, 12, 117, 16, 64], ⟨368, true, (172709/1000000)⟩⟩, ⟨.polynomial 122, [28, 109, 35, 115, 81], ⟨57, true, (209149/1000000)⟩⟩, ⟨.polynomial 122, [29, 110, 36, 116, 28], ⟨237, true, (198509/1000000)⟩⟩]
def state98 : List Endpoint := [⟨237, true, (198509/1000000)⟩, ⟨57, true, (209149/1000000)⟩, ⟨368, true, (172709/1000000)⟩, ⟨139, true, (141079/1000000)⟩, ⟨129, true, (110287/1000000)⟩, ⟨579, true, (90387/500000)⟩, ⟨457, true, (12583/125000)⟩, ⟨59, true, (43531/200000)⟩] ++ state97
theorem checked98 : replayWithCorners facts clauses state97 steps98 = some state98 := by
  decide +kernel

def steps99 : List Step := [⟨.polynomial 131, [37, 39, 122, 62, 51], ⟨347, true, (35687/200000)⟩⟩, ⟨.polynomial 112, [118, 63, 72, 112, 84], ⟨578, true, (58107/500000)⟩⟩, ⟨.polynomial 20, [34, 108, 6, 110, 91], ⟨149, true, (3347/31250)⟩⟩, ⟨.polynomial 86, [36, 123, 20, 127, 12, 49, 91], ⟨46, true, (154219/1000000)⟩⟩, ⟨.polynomial 87, [1, 128, 8, 0, 36, 50, 96], ⟨69, true, (142391/1000000)⟩⟩, ⟨.polynomial 128, [119, 125, 22, 128, 118, 51, 70], ⟨138, true, (62553/200000)⟩⟩, ⟨.polynomial 89, [115, 43, 17, 128, 119, 7, 57], ⟨345, true, (1991/10000)⟩⟩, ⟨.polynomial 90, [120, 76, 23, 44, 17, 129, 93], ⟨78, true, (56917/250000)⟩⟩]
def state99 : List Endpoint := [⟨78, true, (56917/250000)⟩, ⟨345, true, (1991/10000)⟩, ⟨138, true, (62553/200000)⟩, ⟨69, true, (142391/1000000)⟩, ⟨46, true, (154219/1000000)⟩, ⟨149, true, (3347/31250)⟩, ⟨578, true, (58107/500000)⟩, ⟨347, true, (35687/200000)⟩] ++ state98
theorem checked99 : replayWithCorners facts clauses state98 steps99 = some state99 := by
  decide +kernel

def kept100 : List Endpoint := [⟨78, true, (56917/250000)⟩, ⟨345, true, (1991/10000)⟩, ⟨138, true, (62553/200000)⟩, ⟨69, true, (142391/1000000)⟩, ⟨46, true, (154219/1000000)⟩, ⟨149, true, (3347/31250)⟩, ⟨578, true, (58107/500000)⟩, ⟨347, true, (35687/200000)⟩, ⟨237, true, (198509/1000000)⟩, ⟨57, true, (209149/1000000)⟩, ⟨368, true, (172709/1000000)⟩, ⟨139, true, (141079/1000000)⟩, ⟨129, true, (110287/1000000)⟩, ⟨579, true, (90387/500000)⟩, ⟨457, true, (12583/125000)⟩, ⟨59, true, (43531/200000)⟩, ⟨247, true, (79113/500000)⟩, ⟨248, true, (155827/1000000)⟩, ⟨389, true, (144941/500000)⟩, ⟨358, true, (177249/1000000)⟩, ⟨246, true, (148333/1000000)⟩, ⟨126, true, (49467/500000)⟩, ⟨56, true, (10549/50000)⟩, ⟨359, true, (25501/50000)⟩, ⟨356, true, (362537/1000000)⟩, ⟨279, true, (377751/1000000)⟩, ⟨259, true, (477283/1000000)⟩, ⟨125, true, (498953/1000000)⟩, ⟨235, true, (5994/15625)⟩, ⟨14, true, (430051/1000000)⟩, ⟨38, true, (178781/500000)⟩, ⟨24, true, (197657/500000)⟩, ⟨249, true, (711561/1000000)⟩, ⟨124, true, (711561/1000000)⟩, ⟨35, true, (11276/15625)⟩, ⟨37, true, (208081/500000)⟩, ⟨478, true, (30379/250000)⟩, ⟨369, false, (73543/250000)⟩, ⟨468, true, (167091/1000000)⟩, ⟨347, false, (350557/1000000)⟩, ⟨17, true, (244051/1000000)⟩, ⟨16, true, (134689/1000000)⟩, ⟨179, true, (52481/500000)⟩, ⟨678, true, (80263/500000)⟩, ⟨156, true, (307043/1000000)⟩, ⟨169, true, (106363/1000000)⟩, ⟨167, true, (201301/1000000)⟩, ⟨135, false, (801929/1000000)⟩, ⟨234, true, (181569/1000000)⟩, ⟨378, true, (21937/125000)⟩, ⟨239, true, (309229/1000000)⟩, ⟨178, true, (124479/1000000)⟩, ⟨279, false, (545293/1000000)⟩, ⟨127, false, (148109/250000)⟩, ⟨37, false, (520651/1000000)⟩, ⟨237, false, (160961/500000)⟩, ⟨589, false, (289176486897/500000000000)⟩, ⟨359, false, (356809/500000)⟩, ⟨349, false, (787056351047/1000000000000)⟩, ⟨345, false, (53784332439/125000000000)⟩, ⟨128, false, (19240418647/25000000000)⟩, ⟨259, false, (356809/500000)⟩, ⟨258, false, (304116158583/500000000000)⟩, ⟨249, false, (13032545921/15625000000)⟩, ⟨124, false, (862467927443/1000000000000)⟩, ⟨245, false, (67299825369/125000000000)⟩, ⟨123, false, (345132999/781250000)⟩, ⟨235, false, (253961/500000)⟩, ⟨234, false, (215445020779/500000000000)⟩, ⟨58, false, (393746358137/500000000000)⟩, ⟨14, false, (138063/200000)⟩, ⟨45, false, (303510717279/500000000000)⟩, ⟨38, false, (385473714229/687500000000)⟩, ⟨35, false, (848339/1000000)⟩, ⟨28, false, (182051047257/343750000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (887009203/1562500000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked100 : references state99 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 26, 27, 28, 29, 30, 33, 34, 35, 39, 40, 41, 42, 45, 47, 48, 50, 51, 52, 54, 56, 60, 62, 64, 67, 68, 69, 70, 71, 78, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] = some kept100 := by decide +kernel

def steps100 : List Step := [⟨.polynomial 27, [81, 32, 45, 48, 11, 20, 64], ⟨369, true, (123383/1000000)⟩⟩, ⟨.polynomial 129, [52, 29, 50, 28, 3, 88, 63], ⟨137, true, (270297/1000000)⟩⟩, ⟨.polynomial 114, [51, 28, 77, 30, 20, 89, 64], ⟨379, true, (240691/1000000)⟩⟩, ⟨.polynomial 91, [52, 97, 3, 92, 33, 89, 57], ⟨268, true, (67941/500000)⟩⟩, ⟨.polynomial 132, [82, 27, 46, 5, 9, 86, 51], ⟨479, true, (97627/1000000)⟩⟩, ⟨.polynomial 92, [82, 98, 96, 29, 20, 86, 42], ⟨15, true, (212823/1000000)⟩⟩, ⟨.polynomial 95, [54, 81, 38, 55, 56, 42, 64], ⟨278, true, (227859/1000000)⟩⟩, ⟨.polynomial 96, [40, 82, 12, 0, 19, 43, 70], ⟨178, true, (24933/200000)⟩⟩]
def state100 : List Endpoint := [⟨178, true, (24933/200000)⟩, ⟨278, true, (227859/1000000)⟩, ⟨15, true, (212823/1000000)⟩, ⟨479, true, (97627/1000000)⟩, ⟨268, true, (67941/500000)⟩, ⟨379, true, (240691/1000000)⟩, ⟨137, true, (270297/1000000)⟩, ⟨369, true, (123383/1000000)⟩] ++ kept100
theorem checked100 : replayWithCorners facts clauses kept100 steps100 = some state100 := by
  decide +kernel

def steps101 : List Step := [⟨.polynomial 116, [39, 50, 37, 33, 103, 3, 72], ⟨79, true, (123497/500000)⟩⟩, ⟨.polynomial 98, [103, 99, 5], ⟨28, true, (160941/500000)⟩⟩, ⟨.polynomial 99, [64, 102, 49], ⟨34, false, (24319/31250)⟩⟩, ⟨.polynomial 100, [84, 104, 35], ⟨56, false, (196401/500000)⟩⟩, ⟨.polynomial 44, [105, 102, 22], ⟨38, true, (358709/1000000)⟩⟩, ⟨.polynomial 45, [106, 16, 12], ⟨39, true, (179387/500000)⟩⟩, ⟨.polynomial 47, [106, 5, 9], ⟨49, true, (437621/1000000)⟩⟩, ⟨.polynomial 48, [24, 15, 21], ⟨58, true, (553031/1000000)⟩⟩]
def state101 : List Endpoint := [⟨58, true, (553031/1000000)⟩, ⟨49, true, (437621/1000000)⟩, ⟨39, true, (179387/500000)⟩, ⟨38, true, (358709/1000000)⟩, ⟨56, false, (196401/500000)⟩, ⟨34, false, (24319/31250)⟩, ⟨28, true, (160941/500000)⟩, ⟨79, true, (123497/500000)⟩] ++ state100
theorem checked101 : replayWithCorners facts clauses state100 steps101 = some state101 := by
  decide +kernel

def steps102 : List Step := [⟨.polynomial 49, [24, 103, 98], ⟨235, true, (384509/1000000)⟩⟩, ⟨.polynomial 50, [106, 102, 16], ⟨239, true, (309383/1000000)⟩⟩, ⟨.polynomial 51, [34, 105, 32], ⟨245, true, (35189/100000)⟩⟩, ⟨.polynomial 102, [39, 82, 104], ⟨469, false, (2371/4000)⟩⟩, ⟨.polynomial 130, [108, 41, 64], ⟨125, true, (498977/1000000)⟩⟩, ⟨.polynomial 54, [42, 107, 67], ⟨127, true, (78647/200000)⟩⟩, ⟨.polynomial 57, [104, 19, 35], ⟨359, true, (102893/200000)⟩⟩, ⟨.polynomial 58, [101, 59, 15], ⟨148, true, (339181/1000000)⟩⟩]
def state102 : List Endpoint := [⟨148, true, (339181/1000000)⟩, ⟨359, true, (102893/200000)⟩, ⟨127, true, (78647/200000)⟩, ⟨125, true, (498977/1000000)⟩, ⟨469, false, (2371/4000)⟩, ⟨245, true, (35189/100000)⟩, ⟨239, true, (309383/1000000)⟩, ⟨235, true, (384509/1000000)⟩] ++ state101
theorem checked102 : replayWithCorners facts clauses state101 steps102 = some state102 := by
  decide +kernel

def steps103 : List Step := [⟨.polynomial 103, [60, 19, 99], ⟨489, true, (312143/1000000)⟩⟩, ⟨.polynomial 104, [101, 31, 68], ⟨568, true, (18487/50000)⟩⟩, ⟨.polynomial 124, [32, 39, 101], ⟨589, true, (97497/250000)⟩⟩, ⟨.polynomial 59, [14, 81], ⟨378, true, (35229/200000)⟩⟩, ⟨.polynomial 61, [11, 93], ⟨234, true, (2846/15625)⟩⟩, ⟨.polynomial 64, [30], ⟨135, false, (8009/10000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [104, 26, 120, 124, 15, 62, 5], ⟨469, true, (103619/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [105, 27, 121, 125, 71, 9, 23], ⟨167, true, (101229/500000)⟩⟩]
def state103 : List Endpoint := [⟨167, true, (101229/500000)⟩, ⟨469, true, (103619/250000)⟩, ⟨135, false, (8009/10000)⟩, ⟨234, true, (2846/15625)⟩, ⟨378, true, (35229/200000)⟩, ⟨589, true, (97497/250000)⟩, ⟨568, true, (18487/50000)⟩, ⟨489, true, (312143/1000000)⟩] ++ state102
theorem checked103 : replayWithCorners facts clauses state102 steps103 = some state103 := by
  decide +kernel

def steps104 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 3,8, false⟩, [105, 56, 54, 125, 19, 51], ⟨368, true, (6909/40000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 2,3, false⟩, [106, 115, 42, 68, 129, 16], ⟨237, true, (9941/50000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [106, 1, 124, 127, 68, 18], ⟨56, true, (21143/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [107, 2, 125, 128, 127, 42, 71], ⟨467, true, (1119/10000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,9, false⟩, [108, 3, 126, 129, 51, 13, 9], ⟨569, true, (29547/100000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [108, 51, 46, 129, 127, 75, 11], ⟨678, true, (80463/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,8, true⟩, [105, 120, 125, 4, 28, 25, 107], ⟨78, false, (374499/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 4,5, false⟩, [106, 121, 126, 5, 20, 40], ⟨457, true, (20177/200000)⟩⟩]
def state104 : List Endpoint := [⟨457, true, (20177/200000)⟩, ⟨78, false, (374499/1000000)⟩, ⟨678, true, (80463/500000)⟩, ⟨569, true, (29547/100000)⟩, ⟨467, true, (1119/10000)⟩, ⟨56, true, (21143/100000)⟩, ⟨237, true, (9941/50000)⟩, ⟨368, true, (6909/40000)⟩] ++ state103
theorem checked104 : replayWithCorners facts clauses state103 steps104 = some state104 := by
  decide +kernel

def kept105 : List Endpoint := [⟨457, true, (20177/200000)⟩, ⟨78, false, (374499/1000000)⟩, ⟨678, true, (80463/500000)⟩, ⟨569, true, (29547/100000)⟩, ⟨467, true, (1119/10000)⟩, ⟨56, true, (21143/100000)⟩, ⟨237, true, (9941/50000)⟩, ⟨368, true, (6909/40000)⟩, ⟨167, true, (101229/500000)⟩, ⟨469, true, (103619/250000)⟩, ⟨135, false, (8009/10000)⟩, ⟨234, true, (2846/15625)⟩, ⟨378, true, (35229/200000)⟩, ⟨148, true, (339181/1000000)⟩, ⟨359, true, (102893/200000)⟩, ⟨125, true, (498977/1000000)⟩, ⟨469, false, (2371/4000)⟩, ⟨239, true, (309383/1000000)⟩, ⟨39, true, (179387/500000)⟩, ⟨38, true, (358709/1000000)⟩, ⟨56, false, (196401/500000)⟩, ⟨34, false, (24319/31250)⟩, ⟨79, true, (123497/500000)⟩, ⟨178, true, (24933/200000)⟩, ⟨278, true, (227859/1000000)⟩, ⟨15, true, (212823/1000000)⟩, ⟨479, true, (97627/1000000)⟩, ⟨379, true, (240691/1000000)⟩, ⟨137, true, (270297/1000000)⟩, ⟨369, true, (123383/1000000)⟩, ⟨345, true, (1991/10000)⟩, ⟨69, true, (142391/1000000)⟩, ⟨46, true, (154219/1000000)⟩, ⟨149, true, (3347/31250)⟩, ⟨578, true, (58107/500000)⟩, ⟨139, true, (141079/1000000)⟩, ⟨129, true, (110287/1000000)⟩, ⟨247, true, (79113/500000)⟩, ⟨248, true, (155827/1000000)⟩, ⟨246, true, (148333/1000000)⟩, ⟨126, true, (49467/500000)⟩, ⟨356, true, (362537/1000000)⟩, ⟨279, true, (377751/1000000)⟩, ⟨259, true, (477283/1000000)⟩, ⟨14, true, (430051/1000000)⟩, ⟨249, true, (711561/1000000)⟩, ⟨124, true, (711561/1000000)⟩, ⟨35, true, (11276/15625)⟩, ⟨478, true, (30379/250000)⟩, ⟨16, true, (134689/1000000)⟩, ⟨279, false, (545293/1000000)⟩, ⟨127, false, (148109/250000)⟩, ⟨37, false, (520651/1000000)⟩, ⟨237, false, (160961/500000)⟩, ⟨589, false, (289176486897/500000000000)⟩, ⟨359, false, (356809/500000)⟩, ⟨349, false, (787056351047/1000000000000)⟩, ⟨345, false, (53784332439/125000000000)⟩, ⟨128, false, (19240418647/25000000000)⟩, ⟨259, false, (356809/500000)⟩, ⟨258, false, (304116158583/500000000000)⟩, ⟨249, false, (13032545921/15625000000)⟩, ⟨124, false, (862467927443/1000000000000)⟩, ⟨245, false, (67299825369/125000000000)⟩, ⟨123, false, (345132999/781250000)⟩, ⟨235, false, (253961/500000)⟩, ⟨234, false, (215445020779/500000000000)⟩, ⟨58, false, (393746358137/500000000000)⟩, ⟨14, false, (138063/200000)⟩, ⟨45, false, (303510717279/500000000000)⟩, ⟨38, false, (385473714229/687500000000)⟩, ⟨35, false, (848339/1000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (887009203/1562500000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked105 : references state104 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 17, 19, 20, 22, 26, 27, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39, 41, 43, 44, 45, 46, 51, 52, 56, 57, 60, 61, 64, 65, 66, 69, 72, 73, 74, 76, 81, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136] = some kept105 := by decide +kernel

def steps105 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 5,1, false⟩, [65, 79, 84, 6, 15, 80], ⟨157, true, (24413/125000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,9, false⟩, [66, 80, 85, 7, 44, 15], ⟨579, true, (45397/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [67, 81, 86, 8, 38, 37, 76], ⟨179, true, (13121/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [67, 81, 43, 89, 45, 30, 0], ⟨679, true, (48197/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [65, 13, 86, 43, 50, 40], ⟨126, true, (12369/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [66, 31, 47, 42, 97, 49, 93], ⟨17, true, (15353/62500)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 3,4, true⟩, [66, 40, 30, 90, 72, 63, 87], ⟨347, false, (87639/250000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,8, true⟩, [58, 15, 90, 2, 45, 20, 55], ⟨468, true, (16741/100000)⟩⟩]
def state105 : List Endpoint := [⟨468, true, (16741/100000)⟩, ⟨347, false, (87639/250000)⟩, ⟨17, true, (15353/62500)⟩, ⟨126, true, (12369/125000)⟩, ⟨679, true, (48197/250000)⟩, ⟨179, true, (13121/125000)⟩, ⟨579, true, (45397/250000)⟩, ⟨157, true, (24413/125000)⟩] ++ kept105
theorem checked105 : replayWithCorners facts clauses kept105 steps105 = some state105 := by
  decide +kernel

def steps106 : List Step := [⟨.barycentric ⟨(2,7,9), 6, 2,4, false⟩, [58, 4, 90, 91, 45, 53], ⟨246, true, (74171/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [19, 8, 37, 88, 90, 86, 22], ⟨478, true, (60793/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,4, false⟩, [26, 6, 36, 14, 1, 55], ⟨247, true, (158761/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [65, 83, 9, 45, 58, 30, 29], ⟨37, true, (83417/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,6, false⟩, [66, 84, 10, 46, 17, 99, 43], ⟨67, true, (7623/62500)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [67, 85, 11, 47, 54, 20, 42], ⟨367, true, (177331/1000000)⟩⟩, ⟨.polynomial 0, [1, 87], ⟨35, true, (360909/500000)⟩⟩, ⟨.polynomial 65, [98, 19], ⟨124, true, (2847/4000)⟩⟩]
def state106 : List Endpoint := [⟨124, true, (2847/4000)⟩, ⟨35, true, (360909/500000)⟩, ⟨367, true, (177331/1000000)⟩, ⟨67, true, (7623/62500)⟩, ⟨37, true, (83417/200000)⟩, ⟨247, true, (158761/1000000)⟩, ⟨478, true, (60793/500000)⟩, ⟨246, true, (74171/500000)⟩] ++ state105
theorem checked106 : replayWithCorners facts clauses state105 steps106 = some state106 := by
  decide +kernel

def steps107 : List Step := [⟨.polynomial 66, [99, 20], ⟨249, true, (2847/4000)⟩⟩, ⟨.polynomial 67, [108, 49, 8], ⟨24, true, (395561/1000000)⟩⟩, ⟨.polynomial 68, [109, 5, 101], ⟨27, true, (4812/15625)⟩⟩, ⟨.polynomial 71, [109, 106, 26], ⟨38, true, (14349/40000)⟩⟩, ⟨.polynomial 72, [109, 14, 95], ⟨14, true, (13489/31250)⟩⟩, ⟨.polynomial 2, [27, 105, 100], ⟨235, true, (19241/50000)⟩⟩, ⟨.polynomial 3, [11, 106, 22], ⟨245, true, (176323/500000)⟩⟩, ⟨.polynomial 107, [84, 14, 105], ⟨469, false, (592741/1000000)⟩⟩]
def state107 : List Endpoint := [⟨469, false, (592741/1000000)⟩, ⟨245, true, (176323/500000)⟩, ⟨235, true, (19241/50000)⟩, ⟨14, true, (13489/31250)⟩, ⟨38, true, (14349/40000)⟩, ⟨27, true, (4812/15625)⟩, ⟨24, true, (395561/1000000)⟩, ⟨249, true, (2847/4000)⟩] ++ state106
theorem checked107 : replayWithCorners facts clauses state106 steps107 = some state107 := by
  decide +kernel

def kept108 : List Endpoint := [⟨469, false, (592741/1000000)⟩, ⟨245, true, (176323/500000)⟩, ⟨235, true, (19241/50000)⟩, ⟨14, true, (13489/31250)⟩, ⟨38, true, (14349/40000)⟩, ⟨27, true, (4812/15625)⟩, ⟨24, true, (395561/1000000)⟩, ⟨249, true, (2847/4000)⟩, ⟨124, true, (2847/4000)⟩, ⟨35, true, (360909/500000)⟩, ⟨367, true, (177331/1000000)⟩, ⟨37, true, (83417/200000)⟩, ⟨247, true, (158761/1000000)⟩, ⟨478, true, (60793/500000)⟩, ⟨246, true, (74171/500000)⟩, ⟨468, true, (16741/100000)⟩, ⟨347, false, (87639/250000)⟩, ⟨679, true, (48197/250000)⟩, ⟨179, true, (13121/125000)⟩, ⟨579, true, (45397/250000)⟩, ⟨78, false, (374499/1000000)⟩, ⟨678, true, (80463/500000)⟩, ⟨569, true, (29547/100000)⟩, ⟨467, true, (1119/10000)⟩, ⟨135, false, (8009/10000)⟩, ⟨234, true, (2846/15625)⟩, ⟨378, true, (35229/200000)⟩, ⟨239, true, (309383/1000000)⟩, ⟨39, true, (179387/500000)⟩, ⟨56, false, (196401/500000)⟩, ⟨34, false, (24319/31250)⟩, ⟨79, true, (123497/500000)⟩, ⟨178, true, (24933/200000)⟩, ⟨278, true, (227859/1000000)⟩, ⟨15, true, (212823/1000000)⟩, ⟨479, true, (97627/1000000)⟩, ⟨379, true, (240691/1000000)⟩, ⟨345, true, (1991/10000)⟩, ⟨149, true, (3347/31250)⟩, ⟨578, true, (58107/500000)⟩, ⟨139, true, (141079/1000000)⟩, ⟨129, true, (110287/1000000)⟩, ⟨16, true, (134689/1000000)⟩, ⟨279, false, (545293/1000000)⟩, ⟨37, false, (520651/1000000)⟩, ⟨237, false, (160961/500000)⟩, ⟨589, false, (289176486897/500000000000)⟩, ⟨359, false, (356809/500000)⟩, ⟨349, false, (787056351047/1000000000000)⟩, ⟨128, false, (19240418647/25000000000)⟩, ⟨259, false, (356809/500000)⟩, ⟨258, false, (304116158583/500000000000)⟩, ⟨249, false, (13032545921/15625000000)⟩, ⟨124, false, (862467927443/1000000000000)⟩, ⟨245, false, (67299825369/125000000000)⟩, ⟨123, false, (345132999/781250000)⟩, ⟨235, false, (253961/500000)⟩, ⟨58, false, (393746358137/500000000000)⟩, ⟨14, false, (138063/200000)⟩, ⟨45, false, (303510717279/500000000000)⟩, ⟨38, false, (385473714229/687500000000)⟩, ⟨35, false, (848339/1000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked108 : references state107 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 20, 21, 22, 25, 26, 27, 28, 34, 35, 36, 41, 42, 44, 45, 46, 47, 48, 49, 50, 51, 54, 57, 58, 59, 60, 73, 74, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept108 := by decide +kernel

def steps108 : List Step := [⟨.polynomial 4, [74, 71, 22], ⟨259, true, (48147/100000)⟩⟩, ⟨.polynomial 74, [73, 72, 18], ⟨279, true, (94697/250000)⟩⟩, ⟨.polynomial 75, [71, 12, 65], ⟨356, true, (363331/1000000)⟩⟩, ⟨.polynomial 76, [72, 39, 22], ⟨359, true, (515279/1000000)⟩⟩, ⟨.polynomial 77, [69, 17, 36], ⟨148, true, (339251/1000000)⟩⟩, ⟨.polynomial 78, [18, 40, 67], ⟨489, true, (312213/1000000)⟩⟩, ⟨.polynomial 126, [69, 45, 27], ⟨568, true, (18507/50000)⟩⟩, ⟨.polynomial 79, [15, 78, 21, 48, 59], ⟨126, true, (49487/500000)⟩⟩]
def state108 : List Endpoint := [⟨126, true, (49487/500000)⟩, ⟨568, true, (18507/50000)⟩, ⟨489, true, (312213/1000000)⟩, ⟨148, true, (339251/1000000)⟩, ⟨359, true, (515279/1000000)⟩, ⟨356, true, (363331/1000000)⟩, ⟨279, true, (94697/250000)⟩, ⟨259, true, (48147/100000)⟩] ++ kept108
theorem checked108 : replayWithCorners facts clauses kept108 steps108 = some state108 := by
  decide +kernel

def steps109 : List Step := [⟨.polynomial 80, [20, 79, 15, 80, 51], ⟨246, true, (74233/500000)⟩⟩, ⟨.polynomial 134, [91, 78, 20, 11, 70], ⟨237, true, (199391/1000000)⟩⟩, ⟨.polynomial 8, [19, 80, 14, 47, 40], ⟨358, true, (89019/500000)⟩⟩, ⟨.polynomial 133, [15, 7, 39, 0, 72], ⟨389, true, (293183/1000000)⟩⟩, ⟨.polynomial 135, [9, 52, 8, 80, 36], ⟨369, true, (61917/500000)⟩⟩, ⟨.polynomial 13, [38, 7, 20, 83, 61], ⟨248, true, (31271/200000)⟩⟩, ⟨.polynomial 111, [5, 49, 21, 37, 14], ⟨247, true, (158819/1000000)⟩⟩, ⟨.polynomial 83, [24, 79, 49, 11, 39], ⟨59, true, (110371/500000)⟩⟩]
def state109 : List Endpoint := [⟨59, true, (110371/500000)⟩, ⟨247, true, (158819/1000000)⟩, ⟨248, true, (31271/200000)⟩, ⟨369, true, (61917/500000)⟩, ⟨389, true, (293183/1000000)⟩, ⟨358, true, (89019/500000)⟩, ⟨237, true, (199391/1000000)⟩, ⟨246, true, (74233/500000)⟩] ++ state108
theorem checked109 : replayWithCorners facts clauses state108 steps109 = some state109 := by
  decide +kernel

def steps110 : List Step := [⟨.polynomial 121, [17, 85, 89, 53, 72], ⟨457, true, (3157/31250)⟩⟩, ⟨.polynomial 85, [90, 13, 16, 86, 73], ⟨579, true, (182503/1000000)⟩⟩, ⟨.polynomial 16, [99, 56, 95, 26, 76], ⟨129, true, (27579/250000)⟩⟩, ⟨.polynomial 127, [98, 12, 95, 16, 48], ⟨368, true, (21707/125000)⟩⟩, ⟨.polynomial 122, [25, 89, 31, 93, 65], ⟨57, true, (10473/50000)⟩⟩, ⟨.polynomial 131, [32, 34, 99, 47, 41], ⟨347, true, (89577/500000)⟩⟩, ⟨.polynomial 112, [95, 48, 55, 91, 67], ⟨578, true, (14589/125000)⟩⟩, ⟨.polynomial 20, [30, 87, 4, 89, 73], ⟨149, true, (107133/1000000)⟩⟩]
def state110 : List Endpoint := [⟨149, true, (107133/1000000)⟩, ⟨578, true, (14589/125000)⟩, ⟨347, true, (89577/500000)⟩, ⟨57, true, (10473/50000)⟩, ⟨368, true, (21707/125000)⟩, ⟨129, true, (27579/250000)⟩, ⟨579, true, (182503/1000000)⟩, ⟨457, true, (3157/31250)⟩] ++ state109
theorem checked110 : replayWithCorners facts clauses state109 steps110 = some state110 := by
  decide +kernel

def steps111 : List Step := [⟨.polynomial 86, [32, 100, 19, 104, 10, 66, 73], ⟨46, true, (30873/200000)⟩⟩, ⟨.polynomial 87, [1, 105, 6, 0, 32, 67, 78], ⟨69, true, (8903/62500)⟩⟩, ⟨.polynomial 89, [93, 37, 15, 104, 96, 5, 46], ⟨345, true, (199803/1000000)⟩⟩, ⟨.polynomial 90, [97, 58, 21, 38, 15, 105, 75], ⟨78, true, (229279/1000000)⟩⟩, ⟨.polynomial 114, [54, 27, 90, 30, 16, 101, 79], ⟨379, true, (121551/500000)⟩⟩, ⟨.polynomial 91, [55, 109, 1, 104, 33, 101, 73], ⟨268, true, (68247/500000)⟩⟩, ⟨.polynomial 132, [95, 26, 48, 3, 6, 99, 54], ⟨479, true, (4923/50000)⟩⟩, ⟨.polynomial 95, [56, 93, 38, 57, 58, 44, 79], ⟨278, true, (228607/1000000)⟩⟩]
def state111 : List Endpoint := [⟨278, true, (228607/1000000)⟩, ⟨479, true, (4923/50000)⟩, ⟨268, true, (68247/500000)⟩, ⟨379, true, (121551/500000)⟩, ⟨78, true, (229279/1000000)⟩, ⟨345, true, (199803/1000000)⟩, ⟨69, true, (8903/62500)⟩, ⟨46, true, (30873/200000)⟩] ++ state110
theorem checked111 : replayWithCorners facts clauses state110 steps111 = some state111 := by
  decide +kernel

def kept112 : List Endpoint := [⟨278, true, (228607/1000000)⟩, ⟨479, true, (4923/50000)⟩, ⟨268, true, (68247/500000)⟩, ⟨379, true, (121551/500000)⟩, ⟨78, true, (229279/1000000)⟩, ⟨345, true, (199803/1000000)⟩, ⟨69, true, (8903/62500)⟩, ⟨149, true, (107133/1000000)⟩, ⟨578, true, (14589/125000)⟩, ⟨347, true, (89577/500000)⟩, ⟨57, true, (10473/50000)⟩, ⟨368, true, (21707/125000)⟩, ⟨129, true, (27579/250000)⟩, ⟨579, true, (182503/1000000)⟩, ⟨457, true, (3157/31250)⟩, ⟨59, true, (110371/500000)⟩, ⟨247, true, (158819/1000000)⟩, ⟨369, true, (61917/500000)⟩, ⟨237, true, (199391/1000000)⟩, ⟨246, true, (74233/500000)⟩, ⟨126, true, (49487/500000)⟩, ⟨356, true, (363331/1000000)⟩, ⟨279, true, (94697/250000)⟩, ⟨259, true, (48147/100000)⟩, ⟨14, true, (13489/31250)⟩, ⟨24, true, (395561/1000000)⟩, ⟨249, true, (2847/4000)⟩, ⟨35, true, (360909/500000)⟩, ⟨37, true, (83417/200000)⟩, ⟨478, true, (60793/500000)⟩, ⟨468, true, (16741/100000)⟩, ⟨347, false, (87639/250000)⟩, ⟨179, true, (13121/125000)⟩, ⟨678, true, (80463/500000)⟩, ⟨139, true, (141079/1000000)⟩, ⟨279, false, (545293/1000000)⟩, ⟨37, false, (520651/1000000)⟩, ⟨237, false, (160961/500000)⟩, ⟨589, false, (289176486897/500000000000)⟩, ⟨359, false, (356809/500000)⟩, ⟨349, false, (787056351047/1000000000000)⟩, ⟨259, false, (356809/500000)⟩, ⟨258, false, (304116158583/500000000000)⟩, ⟨249, false, (13032545921/15625000000)⟩, ⟨124, false, (862467927443/1000000000000)⟩, ⟨245, false, (67299825369/125000000000)⟩, ⟨123, false, (345132999/781250000)⟩, ⟨235, false, (253961/500000)⟩, ⟨58, false, (393746358137/500000000000)⟩, ⟨14, false, (138063/200000)⟩, ⟨45, false, (303510717279/500000000000)⟩, ⟨38, false, (385473714229/687500000000)⟩, ⟨35, false, (848339/1000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked112 : references state111 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 22, 23, 24, 29, 30, 31, 35, 38, 39, 41, 43, 45, 47, 48, 50, 53, 72, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept112 := by decide +kernel

def steps112 : List Step := [⟨.polynomial 116, [25, 32, 24, 22, 72, 1, 44], ⟨79, true, (49667/200000)⟩⟩, ⟨.polynomial 98, [72, 68, 3], ⟨28, true, (161247/500000)⟩⟩, ⟨.polynomial 99, [38, 71, 33], ⟨34, false, (778207/1000000)⟩⟩, ⟨.polynomial 100, [55, 73, 24], ⟨56, false, (49001/125000)⟩⟩, ⟨.polynomial 44, [74, 71, 15], ⟨38, true, (44957/125000)⟩⟩, ⟨.polynomial 45, [75, 11, 22], ⟨39, true, (179641/500000)⟩⟩, ⟨.polynomial 48, [16, 10, 14], ⟨58, true, (555451/1000000)⟩⟩, ⟨.polynomial 49, [25, 71, 67], ⟨235, true, (385391/1000000)⟩⟩]
def state112 : List Endpoint := [⟨235, true, (385391/1000000)⟩, ⟨58, true, (555451/1000000)⟩, ⟨39, true, (179641/500000)⟩, ⟨38, true, (44957/125000)⟩, ⟨56, false, (49001/125000)⟩, ⟨34, false, (778207/1000000)⟩, ⟨28, true, (161247/500000)⟩, ⟨79, true, (49667/200000)⟩] ++ kept112
theorem checked112 : replayWithCorners facts clauses kept112 steps112 = some state112 := by
  decide +kernel

def steps113 : List Step := [⟨.polynomial 50, [74, 70, 25], ⟨239, true, (154917/500000)⟩⟩, ⟨.polynomial 51, [25, 73, 23], ⟨245, true, (352843/1000000)⟩⟩, ⟨.polynomial 102, [29, 53, 72], ⟨469, false, (592617/1000000)⟩⟩, ⟨.polynomial 57, [71, 14, 24], ⟨359, true, (103721/200000)⟩⟩, ⟨.polynomial 103, [41, 13, 65], ⟨489, true, (156523/500000)⟩⟩, ⟨.polynomial 104, [67, 21, 46], ⟨568, true, (185319/500000)⟩⟩, ⟨.polynomial 124, [22, 27, 67], ⟨589, true, (78443/200000)⟩⟩, ⟨.polynomial 59, [10, 51], ⟨378, true, (17661/100000)⟩⟩]
def state113 : List Endpoint := [⟨378, true, (17661/100000)⟩, ⟨589, true, (78443/200000)⟩, ⟨568, true, (185319/500000)⟩, ⟨489, true, (156523/500000)⟩, ⟨359, true, (103721/200000)⟩, ⟨469, false, (592617/1000000)⟩, ⟨245, true, (352843/1000000)⟩, ⟨239, true, (154917/500000)⟩] ++ state112
theorem checked113 : replayWithCorners facts clauses state112 steps113 = some state113 := by
  decide +kernel

def steps114 : List Step := [⟨.polynomial 61, [8, 61], ⟨234, true, (91281/500000)⟩⟩, ⟨.polynomial 64, [22], ⟨135, false, (800197/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 2,3, false⟩, [70, 78, 28, 46, 91, 10], ⟨237, true, (24959/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [70, 30, 86, 89, 46, 12], ⟨56, true, (211857/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [71, 31, 87, 90, 89, 29, 49], ⟨467, true, (112031/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,9, false⟩, [72, 32, 88, 91, 36, 9, 6], ⟨569, true, (298589/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [72, 36, 32, 91, 89, 52, 8], ⟨678, true, (40303/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,8, true⟩, [70, 83, 87, 4, 21, 18, 71], ⟨78, false, (187107/500000)⟩⟩]
def state114 : List Endpoint := [⟨78, false, (187107/500000)⟩, ⟨678, true, (40303/250000)⟩, ⟨569, true, (298589/1000000)⟩, ⟨467, true, (112031/1000000)⟩, ⟨56, true, (211857/1000000)⟩, ⟨237, true, (24959/125000)⟩, ⟨135, false, (800197/1000000)⟩, ⟨234, true, (91281/500000)⟩] ++ state113
theorem checked114 : replayWithCorners facts clauses state113 steps114 = some state114 := by
  decide +kernel

def steps115 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 4,5, false⟩, [71, 84, 88, 5, 14, 29], ⟨457, true, (25297/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,9, false⟩, [72, 85, 89, 6, 48, 13], ⟨579, true, (22889/125000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [73, 86, 90, 7, 38, 60, 81], ⟨179, true, (104973/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [73, 86, 47, 93, 49, 30, 0], ⟨679, true, (193561/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [71, 29, 50, 44, 100, 52, 96], ⟨17, true, (30849/125000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,4, false⟩, [64, 1, 91, 92, 45, 55], ⟨246, true, (5939/40000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 4,8, true⟩, [69, 4, 33, 90, 91, 88, 17], ⟨478, true, (30419/250000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,4, false⟩, [20, 3, 32, 10, 1, 57], ⟨247, true, (7961/50000)⟩⟩]
def state115 : List Endpoint := [⟨247, true, (7961/50000)⟩, ⟨478, true, (30419/250000)⟩, ⟨246, true, (5939/40000)⟩, ⟨17, true, (30849/125000)⟩, ⟨679, true, (193561/1000000)⟩, ⟨179, true, (104973/1000000)⟩, ⟨579, true, (22889/125000)⟩, ⟨457, true, (25297/250000)⟩] ++ state114
theorem checked115 : replayWithCorners facts clauses state114 steps115 = some state115 := by
  decide +kernel

def kept116 : List Endpoint := [⟨247, true, (7961/50000)⟩, ⟨478, true, (30419/250000)⟩, ⟨246, true, (5939/40000)⟩, ⟨17, true, (30849/125000)⟩, ⟨679, true, (193561/1000000)⟩, ⟨579, true, (22889/125000)⟩, ⟨457, true, (25297/250000)⟩, ⟨78, false, (187107/500000)⟩, ⟨678, true, (40303/250000)⟩, ⟨569, true, (298589/1000000)⟩, ⟨467, true, (112031/1000000)⟩, ⟨56, true, (211857/1000000)⟩, ⟨237, true, (24959/125000)⟩, ⟨135, false, (800197/1000000)⟩, ⟨234, true, (91281/500000)⟩, ⟨378, true, (17661/100000)⟩, ⟨239, true, (154917/500000)⟩, ⟨39, true, (179641/500000)⟩, ⟨38, true, (44957/125000)⟩, ⟨56, false, (49001/125000)⟩, ⟨34, false, (778207/1000000)⟩, ⟨79, true, (49667/200000)⟩, ⟨278, true, (228607/1000000)⟩, ⟨479, true, (4923/50000)⟩, ⟨379, true, (121551/500000)⟩, ⟨345, true, (199803/1000000)⟩, ⟨69, true, (8903/62500)⟩, ⟨149, true, (107133/1000000)⟩, ⟨578, true, (14589/125000)⟩, ⟨368, true, (21707/125000)⟩, ⟨369, true, (61917/500000)⟩, ⟨356, true, (363331/1000000)⟩, ⟨35, true, (360909/500000)⟩, ⟨139, true, (141079/1000000)⟩, ⟨279, false, (545293/1000000)⟩, ⟨37, false, (520651/1000000)⟩, ⟨237, false, (160961/500000)⟩, ⟨589, false, (289176486897/500000000000)⟩, ⟨359, false, (356809/500000)⟩, ⟨349, false, (787056351047/1000000000000)⟩, ⟨259, false, (356809/500000)⟩, ⟨258, false, (304116158583/500000000000)⟩, ⟨249, false, (13032545921/15625000000)⟩, ⟨235, false, (253961/500000)⟩, ⟨14, false, (138063/200000)⟩, ⟨35, false, (848339/1000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked116 : references state115 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 23, 26, 27, 28, 29, 31, 32, 33, 35, 37, 38, 39, 40, 43, 49, 53, 59, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 79, 81, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept116 := by decide +kernel

def steps116 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [37, 46, 5, 28, 32, 18, 17], ⟨37, true, (13053/31250)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,6, false⟩, [38, 47, 6, 29, 12, 61, 27], ⟨67, true, (122091/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [39, 48, 7, 30, 33, 31, 32], ⟨367, true, (178119/1000000)⟩⟩, ⟨.polynomial 0, [1, 50], ⟨35, true, (721941/1000000)⟩⟩, ⟨.polynomial 65, [60, 14], ⟨124, true, (711881/1000000)⟩⟩, ⟨.polynomial 66, [61, 15], ⟨249, true, (711881/1000000)⟩⟩, ⟨.polynomial 68, [70, 4, 62], ⟨27, true, (308091/1000000)⟩⟩, ⟨.polynomial 72, [69, 10, 56], ⟨14, true, (54099/125000)⟩⟩]
def state116 : List Endpoint := [⟨14, true, (54099/125000)⟩, ⟨27, true, (308091/1000000)⟩, ⟨249, true, (711881/1000000)⟩, ⟨124, true, (711881/1000000)⟩, ⟨35, true, (721941/1000000)⟩, ⟨367, true, (178119/1000000)⟩, ⟨67, true, (122091/1000000)⟩, ⟨37, true, (13053/31250)⟩] ++ kept116
theorem checked116 : replayWithCorners facts clauses kept116 steps116 = some state116 := by
  decide +kernel

def steps117 : List Step := [⟨.polynomial 2, [20, 65, 61], ⟨235, true, (48209/125000)⟩⟩, ⟨.polynomial 3, [9, 66, 15], ⟨245, true, (5522/15625)⟩⟩, ⟨.polynomial 107, [52, 12, 65], ⟨469, false, (18519/31250)⟩⟩, ⟨.polynomial 4, [69, 66, 20], ⟨259, true, (484589/1000000)⟩⟩, ⟨.polynomial 74, [68, 67, 16], ⟨279, true, (379561/1000000)⟩⟩, ⟨.polynomial 75, [66, 10, 60], ⟨356, true, (364119/1000000)⟩⟩, ⟨.polynomial 76, [67, 38, 19], ⟨359, true, (259607/500000)⟩⟩, ⟨.polynomial 78, [16, 38, 61], ⟨489, true, (19571/62500)⟩⟩]
def state117 : List Endpoint := [⟨489, true, (19571/62500)⟩, ⟨359, true, (259607/500000)⟩, ⟨356, true, (364119/1000000)⟩, ⟨279, true, (379561/1000000)⟩, ⟨259, true, (484589/1000000)⟩, ⟨469, false, (18519/31250)⟩, ⟨245, true, (5522/15625)⟩, ⟨235, true, (48209/125000)⟩] ++ state116
theorem checked117 : replayWithCorners facts clauses state116 steps117 = some state117 := by
  decide +kernel

def steps118 : List Step := [⟨.polynomial 126, [63, 44, 24], ⟨568, true, (92731/250000)⟩⟩, ⟨.polynomial 80, [17, 72, 11, 73, 51], ⟨246, true, (74283/500000)⟩⟩, ⟨.polynomial 134, [84, 71, 17, 9, 63], ⟨237, true, (25011/125000)⟩⟩, ⟨.polynomial 8, [15, 73, 37, 44, 39], ⟨358, true, (22327/125000)⟩⟩, ⟨.polynomial 133, [38, 5, 37, 0, 65], ⟨389, true, (36971/125000)⟩⟩, ⟨.polynomial 111, [3, 44, 15, 31, 10], ⟨247, true, (159263/1000000)⟩⟩, ⟨.polynomial 121, [12, 75, 79, 47, 65], ⟨457, true, (25323/250000)⟩⟩, ⟨.polynomial 85, [80, 8, 11, 76, 66], ⟨579, true, (36759/200000)⟩⟩]
def state118 : List Endpoint := [⟨579, true, (36759/200000)⟩, ⟨457, true, (25323/250000)⟩, ⟨247, true, (159263/1000000)⟩, ⟨389, true, (36971/125000)⟩, ⟨358, true, (22327/125000)⟩, ⟨237, true, (25011/125000)⟩, ⟨246, true, (74283/500000)⟩, ⟨568, true, (92731/250000)⟩] ++ state117
theorem checked118 : replayWithCorners facts clauses state117 steps118 = some state118 := by
  decide +kernel

def steps119 : List Step := [⟨.polynomial 16, [89, 51, 85, 19, 68], ⟨129, true, (55169/500000)⟩⟩, ⟨.polynomial 127, [88, 8, 85, 11, 44], ⟨368, true, (174381/1000000)⟩⟩, ⟨.polynomial 122, [19, 79, 25, 83, 62], ⟨57, true, (26209/125000)⟩⟩, ⟨.polynomial 131, [26, 28, 89, 42, 34], ⟨347, true, (35941/200000)⟩⟩, ⟨.polynomial 112, [85, 43, 50, 81, 64], ⟨578, true, (117063/1000000)⟩⟩, ⟨.polynomial 20, [23, 77, 4, 79, 69], ⟨149, true, (107153/1000000)⟩⟩, ⟨.polynomial 89, [81, 29, 10, 92, 84, 3, 37], ⟨345, true, (200303/1000000)⟩⟩, ⟨.polynomial 90, [85, 52, 15, 30, 10, 93, 70], ⟨78, true, (9219/40000)⟩⟩]
def state119 : List Endpoint := [⟨78, true, (9219/40000)⟩, ⟨345, true, (200303/1000000)⟩, ⟨149, true, (107153/1000000)⟩, ⟨578, true, (117063/1000000)⟩, ⟨347, true, (35941/200000)⟩, ⟨57, true, (26209/125000)⟩, ⟨368, true, (174381/1000000)⟩, ⟨129, true, (55169/500000)⟩] ++ state118
theorem checked119 : replayWithCorners facts clauses state118 steps119 = some state119 := by
  decide +kernel

def kept120 : List Endpoint := [⟨78, true, (9219/40000)⟩, ⟨345, true, (200303/1000000)⟩, ⟨149, true, (107153/1000000)⟩, ⟨578, true, (117063/1000000)⟩, ⟨347, true, (35941/200000)⟩, ⟨57, true, (26209/125000)⟩, ⟨368, true, (174381/1000000)⟩, ⟨129, true, (55169/500000)⟩, ⟨579, true, (36759/200000)⟩, ⟨457, true, (25323/250000)⟩, ⟨247, true, (159263/1000000)⟩, ⟨389, true, (36971/125000)⟩, ⟨237, true, (25011/125000)⟩, ⟨359, true, (259607/500000)⟩, ⟨356, true, (364119/1000000)⟩, ⟨279, true, (379561/1000000)⟩, ⟨259, true, (484589/1000000)⟩, ⟨235, true, (48209/125000)⟩, ⟨14, true, (54099/125000)⟩, ⟨249, true, (711881/1000000)⟩, ⟨124, true, (711881/1000000)⟩, ⟨37, true, (13053/31250)⟩, ⟨478, true, (30419/250000)⟩, ⟨467, true, (112031/1000000)⟩, ⟨135, false, (800197/1000000)⟩, ⟨234, true, (91281/500000)⟩, ⟨378, true, (17661/100000)⟩, ⟨239, true, (154917/500000)⟩, ⟨38, true, (44957/125000)⟩, ⟨139, true, (141079/1000000)⟩, ⟨37, false, (520651/1000000)⟩, ⟨359, false, (356809/500000)⟩, ⟨349, false, (787056351047/1000000000000)⟩, ⟨258, false, (304116158583/500000000000)⟩, ⟨249, false, (13032545921/15625000000)⟩, ⟨235, false, (253961/500000)⟩, ⟨35, false, (848339/1000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked120 : references state119 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 17, 18, 19, 20, 23, 24, 26, 27, 31, 33, 42, 45, 46, 47, 48, 50, 65, 67, 70, 71, 73, 74, 75, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 98] = some kept120 := by decide +kernel

def steps120 : List Step := [⟨.polynomial 114, [26, 16, 37, 17, 11, 47, 33], ⟨379, true, (244901/1000000)⟩⟩, ⟨.polynomial 91, [27, 54, 1, 49, 29, 47, 31], ⟨268, true, (136957/1000000)⟩⟩, ⟨.polynomial 136, [41, 6, 31, 11, 15, 42, 26], ⟨479, true, (99087/1000000)⟩⟩, ⟨.polynomial 95, [28, 40, 22, 29, 30, 25, 35], ⟨278, true, (57303/250000)⟩⟩, ⟨.polynomial 96, [24, 41, 6, 0, 11, 26, 38], ⟨178, true, (124917/1000000)⟩⟩, ⟨.polynomial 98, [58, 54, 3], ⟨28, true, (322957/1000000)⟩⟩, ⟨.polynomial 44, [58, 55, 12], ⟨38, true, (360381/1000000)⟩⟩, ⟨.polynomial 137, [58, 12, 16], ⟨45, true, (100991/250000)⟩⟩]
def state120 : List Endpoint := [⟨45, true, (100991/250000)⟩, ⟨38, true, (360381/1000000)⟩, ⟨28, true, (322957/1000000)⟩, ⟨178, true, (124917/1000000)⟩, ⟨278, true, (57303/250000)⟩, ⟨479, true, (99087/1000000)⟩, ⟨268, true, (136957/1000000)⟩, ⟨379, true, (244901/1000000)⟩] ++ kept120
theorem checked120 : replayWithCorners facts clauses kept120 steps120 = some state120 := by
  decide +kernel

def steps121 : List Step := [⟨.polynomial 49, [20, 55, 51], ⟨235, true, (48261/125000)⟩⟩, ⟨.polynomial 51, [19, 56, 18], ⟨245, true, (70711/200000)⟩⟩, ⟨.polynomial 57, [53, 9, 18], ⟨359, true, (16303/31250)⟩⟩, ⟨.polynomial 138, [20, 34, 49], ⟨456, true, (306323/1000000)⟩⟩, ⟨.polynomial 103, [34, 9, 49], ⟨489, true, (313763/1000000)⟩⟩, ⟨.polynomial 124, [16, 21, 50], ⟨589, true, (196929/500000)⟩⟩, ⟨.polynomial 59, [7, 44], ⟨378, true, (88483/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 2,3, false⟩, [51, 58, 20, 36, 69, 6], ⟨237, true, (200293/1000000)⟩⟩]
def state121 : List Endpoint := [⟨237, true, (200293/1000000)⟩, ⟨378, true, (88483/500000)⟩, ⟨589, true, (196929/500000)⟩, ⟨489, true, (313763/1000000)⟩, ⟨456, true, (306323/1000000)⟩, ⟨359, true, (16303/31250)⟩, ⟨245, true, (70711/200000)⟩, ⟨235, true, (48261/125000)⟩] ++ state120
theorem checked121 : replayWithCorners facts clauses state120 steps121 = some state121 := by
  decide +kernel

def kept122 : List Endpoint := [⟨237, true, (200293/1000000)⟩, ⟨378, true, (88483/500000)⟩, ⟨589, true, (196929/500000)⟩, ⟨489, true, (313763/1000000)⟩, ⟨456, true, (306323/1000000)⟩, ⟨359, true, (16303/31250)⟩, ⟨245, true, (70711/200000)⟩, ⟨235, true, (48261/125000)⟩, ⟨45, true, (100991/250000)⟩, ⟨38, true, (360381/1000000)⟩, ⟨28, true, (322957/1000000)⟩, ⟨178, true, (124917/1000000)⟩, ⟨379, true, (244901/1000000)⟩, ⟨345, true, (200303/1000000)⟩, ⟨347, true, (35941/200000)⟩, ⟨356, true, (364119/1000000)⟩, ⟨279, true, (379561/1000000)⟩, ⟨259, true, (484589/1000000)⟩, ⟨14, true, (54099/125000)⟩, ⟨249, true, (711881/1000000)⟩, ⟨359, false, (356809/500000)⟩, ⟨235, false, (253961/500000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked122 : references state121 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 15, 17, 20, 30, 31, 32, 34, 35, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 70] = some kept122 := by decide +kernel

def steps122 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 5,9, false⟩, [21, 27, 31, 0, 17, 5], ⟨579, true, (184249/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 4,8, true⟩, [21, 0, 13, 28, 29, 26, 4], ⟨478, true, (12177/100000)⟩⟩]
def state122 : List Endpoint := [⟨478, true, (12177/100000)⟩, ⟨579, true, (184249/1000000)⟩] ++ kept122
theorem checked122 : replayWithCorners facts clauses kept122 steps122 = some state122 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-360381/1000000),[])]
def factor2 : Polynomial := [(1,[5]), (-1,[0]), ((-54099/125000),[])]
def factor3 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor4 : Polynomial := [(1,[2]), (-1,[1]), ((-48261/125000),[])]
def factor5 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-711881/1000000),[])]
def factor6 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-484589/1000000),[])]
def factor7 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor8 : Polynomial := [((799697/1000000),[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])]
def factor9 : Polynomial := [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12]), ((-313763/1000000),[])]
def factor10 : Polynomial := [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12]), ((-196929/500000),[])]
def factor11 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), (-1,[2, 9]), ((-88483/500000),[])]
def factor15 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-12177/100000),[])]
def factor16 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-184249/1000000),[])]
def factor17 : Polynomial := [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3]), ((-35941/200000),[])]
def factor18 : Polynomial := [(-1,[6, 9]), (1,[1, 9]), (1,[7, 8]), (-1,[1, 7]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-93/1000),[])]
def factor22 : Polynomial := [(-1,[8, 11]), (1,[5, 8]), (1,[9, 10]), (-1,[5, 10]), ((-124917/1000000),[])]
def factor23 : Polynomial := [(-1,[10, 13]), (1,[9, 10]), (1,[8, 13]), (1,[11, 12]), (-1,[8, 11]), (-1,[9, 12]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-379561/1000000),[])]
def factor25 : Polynomial := [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2]), ((-364119/1000000),[])]
def factor26 : Polynomial := [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8]), ((-93/1000),[])]
def factor27 : Polynomial := [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[5]),(-1,[3])]
def factor29 : Polynomial := [(1,[2]),(-1,[4])]
def factor30 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor33 : Polynomial := [(-1,[6]), (1,[1])]
def factor34 : Polynomial := [(1,[4]),(-1,[3])]
def factor35 : Polynomial := [((149009/250000),[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])]
def factor36 : Polynomial := [((129289/200000),[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])]
def factor37 : Polynomial := [(1,[4, 7]), (-1,[3, 4]), (-1,[7]), (-1,[6]), ((693677/1000000),[]), (1,[3, 6])]
def factor38 : Polynomial := [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10]), ((-322957/1000000),[])]
def factor39 : Polynomial := [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2]), ((-16303/31250),[])]
def factor40 : Polynomial := [(1,[6, 9]), (-1,[6]), (-1,[4, 9]), (-1,[7, 8]), (1,[4, 7]), (1,[8]), ((-93/1000),[])]
def factor41 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41]
theorem coordinateFactors_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state122, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨38, true, (360381/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((360381/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (54099/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((54099/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (48261/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((48261/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (711881/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((711881/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (484589/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((484589/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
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
  · have he := hb (⟨345, true, (200303/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change (((200303/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,5)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨489, true, (313763/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,8,9) false hs (by decide) (by decide +kernel)
    change (((313763/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,8,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨589, true, (196929/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,8,9) false hs (by decide) (by decide +kernel)
    change (((196929/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,8,9)) at he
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
  · have he := hb (⟨236, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨378, true, (88483/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)
    change (((88483/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,8)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (12177/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((12177/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (184249/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((184249/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨347, true, (35941/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change (((35941/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨267, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨178, true, (124917/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,8) false hs (by decide) (by decide +kernel)
    change (((124917/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,8)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨789, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (7,8,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (7,8,9)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (379561/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((379561/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, true, (364119/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)
    change (((364119/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.order
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.contact_order
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := hb (⟨45, true, (100991/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)
    change (((100991/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,5)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨245, true, (70711/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)
    change (((70711/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,5)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨456, true, (306323/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,6) true hs (by decide) (by decide +kernel)
    change (((306323/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,6)) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨28, true, (322957/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)
    change (((322957/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,8)) at he
    rw [← hsg] at he
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨359, true, (16303/31250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)
    change (((16303/31250):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,9)) at he
    rw [← hsg] at he
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨567, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨36, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor41
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((56127/200000),(178523/500000)), ((747/2000),(46739/125000)), ((189897/250000),(783373/1000000)), ((361011/500000),(152899/200000)), ((354861/500000),(733057/1000000)), ((694589/1000000),(3401/4000)), ((647/1600),(16187/40000)), ((135537/500000),(68097/250000)), ((645979/1000000),(132009/200000)), ((602763/1000000),(137291/200000)), ((986643/1000000),1), ((335187/1000000),(18883/50000)), ((72713/500000),(73263/500000)), ((990389/1000000),1)]

def box0 : Box := [((91549/500000),(54621/125000)), ((340417/1000000),(462251/1000000)), ((145301/200000),(848339/1000000)), ((70499/125000),(848339/1000000)), ((277643/500000),(848339/1000000)), ((61589/100000),(2718/3125)), ((340417/1000000),(265887/500000)), ((35889/200000),(422151/1000000)), ((543473/1000000),(848339/1000000)), ((472199/1000000),(767721/1000000)), ((428819/500000),1), ((74379/250000),(31657/55000)), ((135437/1000000),(27877/100000)), ((383689/500000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(91549/500000)⟩, ⟨1,11,true,(74379/250000)⟩, ⟨2,0,false,(54621/125000)⟩, ⟨2,5,true,(61589/100000)⟩, ⟨3,12,true,(135437/1000000)⟩, ⟨4,1,false,(462251/1000000)⟩, ⟨4,2,true,(145301/200000)⟩, ⟨5,12,false,(27877/100000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpppmp.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((91549/500000),(54621/125000)), ((340417/1000000),(462251/1000000)), ((145301/200000),(415581/500000)), ((318779/500000),(848339/1000000)), ((310013/500000),(420653/500000)), ((61589/100000),(2718/3125)), ((340417/1000000),(265887/500000)), ((35889/200000),(422151/1000000)), ((543473/1000000),(848339/1000000)), ((472199/1000000),(767721/1000000)), ((466023/500000),1), ((74379/250000),(99469/200000)), ((135437/1000000),(27877/100000)), ((808243/1000000),1)]
def cutGroup1 : List Cut := [⟨5,13,true,(808243/1000000)⟩, ⟨6,4,true,(310013/500000)⟩, ⟨7,2,false,(415581/500000)⟩, ⟨7,3,true,(318779/500000)⟩, ⟨7,10,true,(466023/500000)⟩, ⟨7,11,false,(508297/1000000)⟩, ⟨8,4,false,(420653/500000)⟩, ⟨9,11,false,(99469/200000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((91549/500000),(54621/125000)), ((340417/1000000),(462251/1000000)), ((145301/200000),(415581/500000)), ((318779/500000),(848339/1000000)), ((310013/500000),(420653/500000)), ((61589/100000),(108531/125000)), ((340417/1000000),(265887/500000)), ((189507/1000000),(400751/1000000)), ((543473/1000000),(766403/1000000)), ((472199/1000000),(23093/31250)), ((466023/500000),1), ((74379/250000),(97027/200000)), ((135437/1000000),(27877/100000)), ((808243/1000000),1)]
def cutGroup2 : List Cut := [⟨10,11,false,(97027/200000)⟩, ⟨11,5,false,(108531/125000)⟩, ⟨12,7,true,(189507/1000000)⟩, ⟨13,7,false,(400751/1000000)⟩, ⟨14,8,false,(83743/100000)⟩, ⟨15,8,false,(778931/1000000)⟩, ⟨16,9,false,(23093/31250)⟩, ⟨17,8,false,(766403/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((91549/500000),(54621/125000)), ((340417/1000000),(462251/1000000)), ((145301/200000),(415581/500000)), ((318779/500000),(848339/1000000)), ((310013/500000),(420653/500000)), ((61589/100000),(108531/125000)), ((178871/500000),(117697/250000)), ((189507/1000000),(369181/1000000)), ((284251/500000),(745659/1000000)), ((266879/500000),(23093/31250)), ((466023/500000),1), ((74379/250000),(97027/200000)), ((135437/1000000),(27877/100000)), ((808243/1000000),1)]
def cutGroup3 : List Cut := [⟨18,6,false,(65429/125000)⟩, ⟨19,7,false,(369181/1000000)⟩, ⟨20,6,true,(178871/500000)⟩, ⟨21,8,false,(745659/1000000)⟩, ⟨22,9,true,(495207/1000000)⟩, ⟨23,9,true,(266879/500000)⟩, ⟨24,8,true,(284251/500000)⟩, ⟨25,6,false,(117697/250000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((189507/1000000),(54621/125000)), ((178871/500000),(462251/1000000)), ((145301/200000),(415581/500000)), ((318779/500000),(848339/1000000)), ((310013/500000),(415581/500000)), ((318779/500000),(866327/1000000)), ((178871/500000),(117697/250000)), ((189507/1000000),(369181/1000000)), ((72857/125000),(745659/1000000)), ((534459/1000000),(23093/31250)), ((466023/500000),1), ((74379/250000),(97027/200000)), ((137407/1000000),(27877/100000)), ((808243/1000000),1)]
def cutGroup4 : List Cut := [⟨26,9,true,(534459/1000000)⟩, ⟨27,8,true,(72857/125000)⟩, ⟨28,5,true,(318779/500000)⟩, ⟨29,4,false,(415581/500000)⟩, ⟨30,0,true,(189507/1000000)⟩, ⟨31,5,false,(866327/1000000)⟩, ⟨32,12,true,(137407/1000000)⟩, ⟨33,1,true,(178871/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((98221/500000),(86707/200000)), ((178871/500000),(462251/1000000)), ((145301/200000),(415581/500000)), ((318779/500000),(1029/1250)), ((318779/500000),(415581/500000)), ((318779/500000),(866327/1000000)), ((178871/500000),(462251/1000000)), ((189507/1000000),(369181/1000000)), ((72857/125000),(745659/1000000)), ((534459/1000000),(23093/31250)), ((466023/500000),1), ((331549/1000000),(97027/200000)), ((138829/1000000),(27877/100000)), ((808243/1000000),1)]
def cutGroup5 : List Cut := [⟨33,6,false,(462251/1000000)⟩, ⟨34,3,false,(415581/500000)⟩, ⟨34,4,true,(318779/500000)⟩, ⟨0,0,true,(98221/500000)⟩, ⟨1,11,true,(331549/1000000)⟩, ⟨35,3,false,(1029/1250)⟩, ⟨2,0,false,(86707/200000)⟩, ⟨3,12,true,(138829/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((98221/500000),(86707/200000)), ((178871/500000),(222537/500000)), ((74383/100000),(405421/500000)), ((694589/1000000),(1029/1250)), ((318779/500000),(810569/1000000)), ((318779/500000),(866327/1000000)), ((178871/500000),(462251/1000000)), ((189507/1000000),(369181/1000000)), ((72857/125000),(745659/1000000)), ((534459/1000000),(23093/31250)), ((959977/1000000),1), ((331549/1000000),(97027/200000)), ((138829/1000000),(136583/500000)), ((103477/125000),1)]
def cutGroup6 : List Cut := [⟨4,1,false,(222537/500000)⟩, ⟨4,2,true,(74383/100000)⟩, ⟨36,4,false,(810569/1000000)⟩, ⟨5,12,false,(136583/500000)⟩, ⟨5,13,true,(103477/125000)⟩, ⟨7,2,false,(405421/500000)⟩, ⟨7,3,true,(694589/1000000)⟩, ⟨7,10,true,(959977/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((98221/500000),(86707/200000)), ((178871/500000),(222537/500000)), ((74383/100000),(405421/500000)), ((694589/1000000),(1029/1250)), ((318779/500000),(387429/500000)), ((318779/500000),(430777/500000)), ((178871/500000),(462251/1000000)), ((51313/250000),(352843/1000000)), ((72857/125000),(745659/1000000)), ((534459/1000000),(355157/500000)), ((959977/1000000),1), ((331549/1000000),(1438/3125)), ((138829/1000000),(135077/500000)), ((103477/125000),1)]
def cutGroup7 : List Cut := [⟨7,11,false,(1438/3125)⟩, ⟨10,12,false,(135077/500000)⟩, ⟨11,5,false,(430777/500000)⟩, ⟨12,7,true,(51313/250000)⟩, ⟨37,4,false,(387429/500000)⟩, ⟨13,7,false,(366743/1000000)⟩, ⟨16,9,false,(355157/500000)⟩, ⟨19,7,false,(352843/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((98221/500000),(86707/200000)), ((178871/500000),(222537/500000)), ((74383/100000),(405421/500000)), ((694589/1000000),(1029/1250)), ((318779/500000),(192241/250000)), ((694589/1000000),(430777/500000)), ((747/2000),(219669/500000)), ((51313/250000),(352843/1000000)), ((154851/250000),(698611/1000000)), ((602763/1000000),(355157/500000)), ((959977/1000000),1), ((331549/1000000),(1438/3125)), ((138829/1000000),(135077/500000)), ((103477/125000),1)]
def cutGroup8 : List Cut := [⟨20,6,true,(747/2000)⟩, ⟨21,8,false,(698611/1000000)⟩, ⟨22,9,true,(136247/250000)⟩, ⟨23,9,true,(602763/1000000)⟩, ⟨25,6,false,(219669/500000)⟩, ⟨27,4,false,(192241/250000)⟩, ⟨27,8,true,(154851/250000)⟩, ⟨28,5,true,(694589/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((106457/500000),(86707/200000)), ((747/2000),(222537/500000)), ((74383/100000),(405421/500000)), ((694589/1000000),(192241/250000)), ((694589/1000000),(192241/250000)), ((694589/1000000),(852413/1000000)), ((747/2000),(219669/500000)), ((51313/250000),(352843/1000000)), ((154851/250000),(698611/1000000)), ((602763/1000000),(355157/500000)), ((959977/1000000),1), ((331549/1000000),(1438/3125)), ((17963/125000),(135077/500000)), ((103477/125000),1)]
def cutGroup9 : List Cut := [⟨30,0,true,(51313/250000)⟩, ⟨31,5,false,(852413/1000000)⟩, ⟨32,12,true,(17963/125000)⟩, ⟨33,1,true,(747/2000)⟩, ⟨34,3,false,(192241/250000)⟩, ⟨34,4,true,(694589/1000000)⟩, ⟨0,0,true,(26581/125000)⟩, ⟨38,0,true,(106457/500000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((106457/500000),(3719/10000)), ((747/2000),(212377/500000)), ((189897/250000),(405421/500000)), ((694589/1000000),(152899/200000)), ((694589/1000000),(38323/50000)), ((694589/1000000),(852413/1000000)), ((747/2000),(219669/500000)), ((51313/250000),(352843/1000000)), ((154851/250000),(698611/1000000)), ((602763/1000000),(355157/500000)), ((959977/1000000),1), ((335187/1000000),(1438/3125)), ((72713/500000),(130909/500000)), ((103477/125000),1)]
def cutGroup10 : List Cut := [⟨1,11,true,(335187/1000000)⟩, ⟨35,0,false,(3719/10000)⟩, ⟨35,3,false,(152899/200000)⟩, ⟨3,12,true,(72713/500000)⟩, ⟨4,1,false,(212377/500000)⟩, ⟨4,2,true,(189897/250000)⟩, ⟨36,4,false,(38323/50000)⟩, ⟨5,12,false,(130909/500000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((106457/500000),(3719/10000)), ((747/2000),(212377/500000)), ((189897/250000),(783373/1000000)), ((361011/500000),(152899/200000)), ((694589/1000000),(38323/50000)), ((694589/1000000),(3401/4000)), ((747/2000),(219669/500000)), ((51313/250000),(352843/1000000)), ((154851/250000),(698611/1000000)), ((602763/1000000),(355157/500000)), ((986643/1000000),1), ((335187/1000000),(18883/50000)), ((72713/500000),(223919/1000000)), ((214493/250000),1)]
def cutGroup11 : List Cut := [⟨5,13,true,(214493/250000)⟩, ⟨7,2,false,(783373/1000000)⟩, ⟨7,3,true,(361011/500000)⟩, ⟨7,10,true,(986643/1000000)⟩, ⟨7,11,false,(18883/50000)⟩, ⟨39,12,false,(247167/1000000)⟩, ⟨10,12,false,(223919/1000000)⟩, ⟨11,5,false,(3401/4000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def box12 : Box := [((106457/500000),(3719/10000)), ((747/2000),(212377/500000)), ((189897/250000),(783373/1000000)), ((361011/500000),(152899/200000)), ((694589/1000000),(733057/1000000)), ((694589/1000000),(3401/4000)), ((747/2000),(16187/40000)), ((226899/1000000),(144631/500000)), ((645979/1000000),(698611/1000000)), ((602763/1000000),(137291/200000)), ((986643/1000000),1), ((335187/1000000),(18883/50000)), ((72713/500000),(223919/1000000)), ((873873/1000000),1)]
def cutGroup12 : List Cut := [⟨11,13,true,(873873/1000000)⟩, ⟨12,7,true,(226899/1000000)⟩, ⟨37,4,false,(733057/1000000)⟩, ⟨37,7,false,(144631/500000)⟩, ⟨16,9,false,(137291/200000)⟩, ⟨18,6,false,(16187/40000)⟩, ⟨18,8,true,(624629/1000000)⟩, ⟨40,8,true,(645979/1000000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some box12 := by
  decide +kernel

def box13 : Box := [((56127/200000),(178523/500000)), ((747/2000),(46739/125000)), ((189897/250000),(783373/1000000)), ((361011/500000),(152899/200000)), ((694589/1000000),(733057/1000000)), ((694589/1000000),(3401/4000)), ((647/1600),(16187/40000)), ((135537/500000),(68097/250000)), ((645979/1000000),(698611/1000000)), ((602763/1000000),(137291/200000)), ((986643/1000000),1), ((335187/1000000),(18883/50000)), ((72713/500000),(73263/500000)), ((990389/1000000),1)]
def cutGroup13 : List Cut := [⟨41,0,false,(178523/500000)⟩, ⟨19,0,true,(56127/200000)⟩, ⟨19,7,false,(68097/250000)⟩, ⟨20,1,false,(46739/125000)⟩, ⟨20,6,true,(647/1600)⟩, ⟨20,7,true,(135537/500000)⟩, ⟨20,12,false,(73263/500000)⟩, ⟨20,13,true,(990389/1000000)⟩]
theorem cutCheck13 : refineBox coordinateFactors box12 cutGroup13 = some box13 := by
  decide +kernel

def cutGroup14 : List Cut := [⟨21,4,true,(354861/500000)⟩, ⟨21,8,false,(132009/200000)⟩]
theorem cutCheck14 : refineBox coordinateFactors box13 cutGroup14 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hbox : BoundsRpppmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state122, e.Holds (areaVars W)) :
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

theorem coordinate_false (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hbox : BoundsRpppmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state122, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor23.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor23 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRpppmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : False := by
  have hs := signs_hold p hc hbox hEHQ hACP hAPR hBHP hBPS hCFQ hHQR hQRS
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
  have hkept41 := retain_endpoints hstate40 retainChecked41
  have hstate41 := replayWithCorners_sound hs hx hr hkept41 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hkept45 := retain_endpoints hstate44 retainChecked45
  have hstate45 := replayWithCorners_sound hs hx hr hkept45 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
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
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hkept68 := retain_endpoints hstate67 retainChecked68
  have hstate68 := replayWithCorners_sound hs hx hr hkept68 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hkept73 := retain_endpoints hstate72 retainChecked73
  have hstate73 := replayWithCorners_sound hs hx hr hkept73 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hkept78 := retain_endpoints hstate77 retainChecked78
  have hstate78 := replayWithCorners_sound hs hx hr hkept78 checked78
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
  have hstate90 := replayWithCorners_sound hs hx hr hstate89 checked90
  have hstate91 := replayWithCorners_sound hs hx hr hstate90 checked91
  have hkept92 := retain_endpoints hstate91 retainChecked92
  have hstate92 := replayWithCorners_sound hs hx hr hkept92 checked92
  have hstate93 := replayWithCorners_sound hs hx hr hstate92 checked93
  have hstate94 := replayWithCorners_sound hs hx hr hstate93 checked94
  have hkept95 := retain_endpoints hstate94 retainChecked95
  have hstate95 := replayWithCorners_sound hs hx hr hkept95 checked95
  have hstate96 := replayWithCorners_sound hs hx hr hstate95 checked96
  have hstate97 := replayWithCorners_sound hs hx hr hstate96 checked97
  have hstate98 := replayWithCorners_sound hs hx hr hstate97 checked98
  have hstate99 := replayWithCorners_sound hs hx hr hstate98 checked99
  have hkept100 := retain_endpoints hstate99 retainChecked100
  have hstate100 := replayWithCorners_sound hs hx hr hkept100 checked100
  have hstate101 := replayWithCorners_sound hs hx hr hstate100 checked101
  have hstate102 := replayWithCorners_sound hs hx hr hstate101 checked102
  have hstate103 := replayWithCorners_sound hs hx hr hstate102 checked103
  have hstate104 := replayWithCorners_sound hs hx hr hstate103 checked104
  have hkept105 := retain_endpoints hstate104 retainChecked105
  have hstate105 := replayWithCorners_sound hs hx hr hkept105 checked105
  have hstate106 := replayWithCorners_sound hs hx hr hstate105 checked106
  have hstate107 := replayWithCorners_sound hs hx hr hstate106 checked107
  have hkept108 := retain_endpoints hstate107 retainChecked108
  have hstate108 := replayWithCorners_sound hs hx hr hkept108 checked108
  have hstate109 := replayWithCorners_sound hs hx hr hstate108 checked109
  have hstate110 := replayWithCorners_sound hs hx hr hstate109 checked110
  have hstate111 := replayWithCorners_sound hs hx hr hstate110 checked111
  have hkept112 := retain_endpoints hstate111 retainChecked112
  have hstate112 := replayWithCorners_sound hs hx hr hkept112 checked112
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
  exact coordinate_false p hbox hs hstate122


end Stage0

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : False := by
  have hbox := BoundsRpppmp.bounds_hold p hc  hEHQ hACP hAPR hBHP hBPS
  exact Stage0.excluded p hc hbox hEHQ hACP hAPR hBHP hBPS hCFQ hHQR hQRS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowx.Rpppmppmm
