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

/-! The scalar contradiction of the AB/EF route Rpppmppmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowx.Rpppmppmp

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

def facts : List SFact := [Bracket.fact (2,5,6) true, Bracket.fact (2,5,7) false, Bracket.fact (0,4,7) true, Bracket.fact (6,9,3) false, Bracket.fact (4,7,9) false, Bracket.fact (4,6,0) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,9) true, Bracket.fact (1,6,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,7,9) true, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) true, Bracket.fact (1,7,8) false, Bracket.fact (7,8,9) true] ++ base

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
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) true :: Bracket.fact (1,7,8) false :: Bracket.fact (7,8,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) true hQRS, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb19 := (Bracket.fact (6,9,3) false) :: (Bracket.fact (4,7,9) false) :: (Bracket.fact (4,6,0) false) :: (Bracket.fact (7,8,5) true) :: tb15
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨0, .hull 4, .central false, .hull 3, false, false⟩, ⟨6, .hull 6, .central true, .hull 5, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩]) ht15 (by rfl)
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

def seeds : List Endpoint := [⟨189, false, (2032288717/4000000000)⟩, ⟨158, false, (70606873631/100000000000)⟩, ⟨457, false, (119935528209/500000000000)⟩, ⟨389, false, (35550655861/55000000000)⟩, ⟨134, false, (427912884013/500000000000)⟩, ⟨345, false, (53784332439/125000000000)⟩, ⟨289, false, (5348597909/6875000000)⟩, ⟨268, false, (1692920262593/5500000000000)⟩, ⟨129, false, (98377796269/250000000000)⟩, ⟨128, false, (19240418647/25000000000)⟩, ⟨259, false, (356809/500000)⟩, ⟨258, false, (304116158583/500000000000)⟩, ⟨125, false, (126110871/156250000)⟩, ⟨249, false, (13032545921/15625000000)⟩, ⟨124, false, (862467927443/1000000000000)⟩, ⟨245, false, (67299825369/125000000000)⟩, ⟨239, false, (253961/500000)⟩, ⟨123, false, (345132999/781250000)⟩, ⟨235, false, (253961/500000)⟩, ⟨89, false, (812533576939/1000000000000)⟩, ⟨49, false, (768748443613/1000000000000)⟩, ⟨45, false, (303510717279/500000000000)⟩, ⟨38, false, (385473714229/687500000000)⟩, ⟨13, false, (117124227357/200000000000)⟩, ⟨35, false, (848339/1000000)⟩, ⟨34, false, (158415918749/200000000000)⟩, ⟨28, false, (182051047257/343750000000)⟩, ⟨27, false, (279688566507/500000000000)⟩, ⟨25, false, (17072426649/25000000000)⟩, ⟨24, false, (67464822417/100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (279/1000)⟩, ⟨135, true, (887009203/1562500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (142411632181/250000000000)⟩, ⟨345, true, (151661/1000000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (117403143211/250000000000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (214795258109/500000000000)⟩, ⟨29, true, (81516268681/500000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (75794833541/200000000000)⟩, ⟨24, true, (310351336099/1000000000000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hbox : BoundsRpppmp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (2032288717/4000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 1 8 9 true
              [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12])] ((2032288717/4000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (70606873631/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((70606873631/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,7) true (119935528209/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 4 5 7 true
              [(1,[4, 9]), (-1,[3, 4]), (-1,[9]), (-1,[8]), (1,[]), (1,[3, 8])] ((119935528209/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (35550655861/55000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((35550655861/55000000000))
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
    cap_seed hs (2,6,8) false (1692920262593/5500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 2 6 8 false
              [(-1,[6, 11]), (1,[1, 11]), (1,[7, 10]), (-1,[1, 7])] ((1692920262593/5500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (98377796269/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((98377796269/250000000000))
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
    cap_seed hs (0,8,9) true (812533576939/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((812533576939/1000000000000))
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
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    List.forall_mem_nil _⟩

namespace C0
def terms : SignedPoly := [((-10137/20000),[]), (1,[(9,2,8)]), (1,[(2,6,7)]), (1,[(8,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C0

namespace C1
def rel : Relation := Relation.fan (2,8,9) 7
def clause : Clause := [[(1,[289]), (-1,[278]), (-1,[789]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,3,1,8,9⟩
def clause : Clause := [[(-1,[123, 289]), (-1,[238, 129]), (1,[239, 128])]]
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
def rel : Relation := Relation.plucker ⟨3,0,4,1,6⟩
def clause : Clause := [[(-1,[34, 136]), (1,[13, 346]), (-1,[36, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,0,3,1,8⟩
def clause : Clause := [[(-1,[34, 148]), (-1,[14, 348]), (1,[48, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨4,2,5,8,9⟩
def clause : Clause := [[(1,[245, 489]), (-1,[248, 459]), (-1,[249, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨4,3,5,6,8⟩
def clause : Clause := [[(1,[345, 468]), (-1,[346, 458]), (-1,[348, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(-1,[25, 357]), (-1,[35, 257]), (1,[57, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨5,2,3,1,7⟩
def clause : Clause := [[(1,[235, 157]), (-1,[125, 357]), (-1,[257, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨6,0,4,7,8⟩
def clause : Clause := [[(1,[46, 678]), (-1,[67, 468]), (-1,[68, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨7,0,4,5,1⟩
def clause : Clause := [[(-1,[47, 157]), (-1,[57, 147]), (1,[17, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨7,4,5,6,8⟩
def clause : Clause := [[(1,[457, 678]), (-1,[467, 578]), (-1,[478, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨8,2,3,4,9⟩
def clause : Clause := [[(-1,[238, 489]), (1,[248, 389]), (-1,[289, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨8,2,1,7,9⟩
def clause : Clause := [[(-1,[128, 789]), (1,[278, 189]), (-1,[289, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨9,0,2,1,8⟩
def clause : Clause := [[(-1,[29, 189]), (-1,[19, 289]), (1,[89, 129])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨9,2,3,1,8⟩
def clause : Clause := [[(-1,[239, 189]), (-1,[129, 389]), (1,[289, 139])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨9,2,4,7,8⟩
def clause : Clause := [[(-1,[249, 789]), (-1,[279, 489]), (1,[289, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 0 4 2 3 5 7
def clause : Clause := [[(-1,[235, 47]), (-1,[357, 24]), (-1,[257, 34]), (1,[237, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 0 4 2 7 8 9
def clause : Clause := [[(1,[278, 49]), (-1,[789, 24]), (-1,[289, 47]), (-1,[279, 48])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 0 4 3 5 6 7
def clause : Clause := [[(-1,[356, 47]), (-1,[567, 34]), (1,[367, 45]), (-1,[357, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 0 6 2 4 1 8
def clause : Clause := [[(-1,[124, 68]), (-1,[148, 26]), (1,[128, 46]), (-1,[248, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 0 7 2 4 1 8
def clause : Clause := [[(1,[124, 78]), (-1,[148, 27]), (-1,[128, 47]), (-1,[248, 17])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 0 8 2 6 7 9
def clause : Clause := [[(-1,[267, 89]), (1,[679, 28]), (-1,[279, 68]), (-1,[269, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.six 2 5 1 7 8 9
def clause : Clause := [[(-1,[178, 259]), (-1,[789, 125]), (-1,[189, 257]), (1,[179, 258])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 2 6 1 7 8 9
def clause : Clause := [[(-1,[178, 269]), (-1,[789, 126]), (-1,[189, 267]), (1,[179, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 2 9 0 3 1 6
def clause : Clause := [[(-1,[13, 269]), (-1,[136, 29]), (1,[16, 239]), (-1,[36, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (1,[569, 123]), (-1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 3 6 2 1 8 9
def clause : Clause := [[(1,[128, 369]), (-1,[189, 236]), (-1,[289, 136]), (-1,[129, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 3 8 0 4 7 9
def clause : Clause := [[(-1,[47, 389]), (-1,[479, 38]), (-1,[79, 348]), (1,[49, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 4 7 0 2 8 9
def clause : Clause := [[(-1,[28, 479]), (-1,[289, 47]), (1,[89, 247]), (-1,[29, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 6 7 2 4 8 9
def clause : Clause := [[(-1,[248, 679]), (-1,[489, 267]), (-1,[289, 467]), (1,[249, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 6 7 3 4 5 8
def clause : Clause := [[(1,[345, 678]), (-1,[458, 367]), (-1,[358, 467]), (-1,[348, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 6 8 0 2 4 7
def clause : Clause := [[(1,[24, 678]), (-1,[247, 68]), (-1,[47, 268]), (-1,[27, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 8 9 0 2 4 7
def clause : Clause := [[(-1,[24, 789]), (1,[247, 89]), (-1,[47, 289]), (-1,[27, 489])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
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
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (1,[279]), (-1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (2,7,8,9)
def clause : Clause := [[(-1,[278]), (1,[289]), (-1,[279]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(1,[356]), (-1,[367]), (-1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (3,7,8,9)
def clause : Clause := [[(-1,[378]), (1,[389]), (-1,[379]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (4,5,6,7)
def clause : Clause := [[(1,[456]), (-1,[467]), (-1,[457]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [[(-1,[567]), (-1,[578]), (1,[568]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.supportPent (3,8,4,7,0) true
def clause : Clause := [(rel.index facts true).getD []]
end C66

namespace C67
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C67

namespace C68
def rel : Relation := Relation.supportPent (4,7,0,6,8) true
def clause : Clause := [(rel.index facts true).getD []]
end C68

namespace C69
def rel : Relation := Relation.supportPent (8,6,0,7,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C69

namespace C70
def rel : Relation := Relation.supportPent (9,1,0,6,8) true
def clause : Clause := [(rel.index facts true).getD []]
end C70

namespace C71
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C71

namespace C72
def rel : Relation := Relation.supportPent (1,7,8,3,2) false
def clause : Clause := [(rel.index facts true).getD []]
end C72

namespace C73
def rel : Relation := Relation.supportPent (8,4,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C73

namespace C74
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C74

namespace C75
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,5,0)]), (-1,[(5,6,7)]), (-1,[(0,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C75

namespace C76
def terms : SignedPoly := [((-10137/20000),[]), (1,[(1,2,4)]), (1,[(2,6,7)]), (1,[(4,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C76

namespace C77
def terms : SignedPoly := [((-10137/20000),[]), (1,[(9,2,4)]), (1,[(2,6,7)]), (1,[(4,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C77

namespace C78
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [[(1,[27]), (-1,[26]), (-1,[267]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [[(1,[259]), (-1,[256]), (-1,[569]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.fan (2,7,9) 6
def clause : Clause := [[(1,[279]), (-1,[267]), (-1,[679]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.fan (3,5,6) 7
def clause : Clause := [[(1,[356]), (-1,[357]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.fan (3,8,9) 7
def clause : Clause := [[(1,[389]), (-1,[378]), (-1,[789]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [[(1,[456]), (-1,[457]), (-1,[567]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.fan (5,6,8) 7
def clause : Clause := [[(1,[568]), (-1,[567]), (-1,[678]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨2,0,6,7,9⟩
def clause : Clause := [[(1,[26, 279]), (-1,[27, 269]), (-1,[29, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨2,3,6,7,9⟩
def clause : Clause := [[(1,[236, 279]), (-1,[237, 269]), (-1,[239, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨2,4,6,7,9⟩
def clause : Clause := [[(1,[246, 279]), (-1,[247, 269]), (-1,[249, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.plucker ⟨2,6,7,8,9⟩
def clause : Clause := [[(-1,[267, 289]), (1,[268, 279]), (-1,[269, 278])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.plucker ⟨6,2,4,1,9⟩
def clause : Clause := [[(-1,[246, 169]), (1,[126, 469]), (-1,[269, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.plucker ⟨6,2,4,7,8⟩
def clause : Clause := [[(1,[246, 678]), (-1,[267, 468]), (-1,[268, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.plucker ⟨7,0,2,4,8⟩
def clause : Clause := [[(-1,[27, 478]), (-1,[47, 278]), (1,[78, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.plucker ⟨7,2,4,6,8⟩
def clause : Clause := [[(1,[247, 678]), (-1,[267, 478]), (-1,[278, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.plucker ⟨7,2,4,8,9⟩
def clause : Clause := [[(-1,[247, 789]), (1,[278, 479]), (-1,[279, 478])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.plucker ⟨8,0,4,6,7⟩
def clause : Clause := [[(1,[48, 678]), (-1,[68, 478]), (-1,[78, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.plucker ⟨8,3,4,5,6⟩
def clause : Clause := [[(-1,[348, 568]), (1,[358, 468]), (-1,[368, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.six 0 4 2 6 7 8
def clause : Clause := [[(-1,[267, 48]), (1,[678, 24]), (-1,[278, 46]), (-1,[268, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.six 0 6 3 4 1 8
def clause : Clause := [[(-1,[134, 68]), (-1,[148, 36]), (1,[138, 46]), (-1,[348, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.six 2 5 3 1 7 8
def clause : Clause := [[(1,[137, 258]), (-1,[178, 235]), (-1,[378, 125]), (-1,[138, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.six 2 5 4 6 7 9
def clause : Clause := [[(-1,[467, 259]), (1,[679, 245]), (-1,[479, 256]), (-1,[469, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.six 2 9 3 5 1 6
def clause : Clause := [[(-1,[135, 269]), (1,[156, 239]), (-1,[136, 259]), (-1,[356, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.six 4 6 2 7 8 9
def clause : Clause := [[(1,[278, 469]), (-1,[789, 246]), (-1,[289, 467]), (-1,[279, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.six 7 8 2 4 5 9
def clause : Clause := [[(-1,[245, 789]), (-1,[459, 278]), (-1,[259, 478]), (1,[249, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.six 8 9 2 4 6 7
def clause : Clause := [[(-1,[246, 789]), (-1,[467, 289]), (-1,[267, 489]), (1,[247, 689])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.supportPent (4,5,9,1,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C115

namespace C116
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C116

namespace C117
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.plucker ⟨4,2,6,7,8⟩
def clause : Clause := [[(-1,[246, 478]), (1,[247, 468]), (-1,[248, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C119

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨signed_clause hs C0.terms (by
      have hS := p.triangle_spread (i := 6) (j := 1) (k := 3) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 9) (b := 2) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 2) (c := 8) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 2)|+|sarea (W 6) (W 7) (W 8)| ≤ sarea (W 9) (W 2) (W 8) at hS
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
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,8,4,7,0) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,7,0,6,8) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,6,0,7,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,1,0,6,8) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,7,8,3,2) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,4,5,9,1) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C74.terms (by
      have h := p.upper_area.2
      norm_num [C74.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C75.terms (by
      have hS := p.triangle_spread (i := 2) (j := 5) (k := 0) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 5) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 5) (c := 0) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 5)|+|sarea (W 6) (W 7) (W 0)| ≤ sarea (W 3) (W 5) (W 0) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 5) := Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 0) := Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C75.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 5) (W 6) (W 7),sarea_cycle (W 0) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C76.terms (by
      have hS := p.triangle_spread (i := 7) (j := 1) (k := 4) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 1) (b := 2) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 2) (c := 4) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 2)|+|sarea (W 6) (W 7) (W 4)| ≤ sarea (W 1) (W 2) (W 4) at hS
      have hb : sarea (W 6) (W 7) (W 2) < 0 := Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C76.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 2) (W 6) (W 7),sarea_cycle (W 4) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C77.terms (by
      have hS := p.triangle_spread (i := 6) (j := 1) (k := 4) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 9) (b := 2) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 2) (c := 4) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 2)|+|sarea (W 6) (W 7) (W 4)| ≤ sarea (W 9) (W 2) (W 4) at hS
      have hb : sarea (W 6) (W 7) (W 2) < 0 := Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C77.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 2) (W 6) (W 7),sarea_cycle (W 4) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel false (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel false (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel false (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,5,9,1,6) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C116.terms (by
      have h := p.upper_area.1
      norm_num [C116.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel true (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [56, 6], ⟨678, false, (11133/62500)⟩⟩, ⟨.polynomial 1, [7, 55, 31], ⟨278, false, (202989/500000)⟩⟩, ⟨.polynomial 2, [2, 34, 32], ⟨179, false, (322073/1000000)⟩⟩, ⟨.polynomial 3, [73, 67, 71, 68, 12], ⟨234, true, (14697/125000)⟩⟩, ⟨.polynomial 4, [74, 57, 72, 61, 20], ⟨128, true, (2489/6250)⟩⟩, ⟨.polynomial 5, [71, 60, 68, 66, 15], ⟨246, true, (126803/1000000)⟩⟩, ⟨.polynomial 6, [67, 59, 65, 61, 13], ⟨259, true, (146991/500000)⟩⟩, ⟨.polynomial 7, [88, 57, 85, 59, 32], ⟨358, true, (16863/125000)⟩⟩]
def state0 : List Endpoint := [⟨358, true, (16863/125000)⟩, ⟨259, true, (146991/500000)⟩, ⟨246, true, (126803/1000000)⟩, ⟨128, true, (2489/6250)⟩, ⟨234, true, (14697/125000)⟩, ⟨179, false, (322073/1000000)⟩, ⟨278, false, (202989/500000)⟩, ⟨678, false, (11133/62500)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [90, 54, 87, 59, 31], ⟨346, true, (39671/250000)⟩⟩, ⟨.polynomial 9, [91, 47, 86, 59, 13], ⟨48, true, (42591/250000)⟩⟩, ⟨.polynomial 10, [6, 48, 75, 60, 14], ⟨248, true, (7109/62500)⟩⟩, ⟨.polynomial 11, [0, 52, 74, 53, 26], ⟨489, true, (5581/40000)⟩⟩, ⟨.polynomial 12, [3, 54, 62, 55, 17], ⟨468, true, (94601/1000000)⟩⟩, ⟨.polynomial 13, [101, 60, 94, 73, 31], ⟨57, true, (9823/50000)⟩⟩, ⟨.polynomial 14, [76, 61, 74, 63, 32], ⟨157, true, (23741/125000)⟩⟩, ⟨.polynomial 15, [88, 2, 87, 52, 14], ⟨46, true, (19589/200000)⟩⟩]
def state1 : List Endpoint := [⟨46, true, (19589/200000)⟩, ⟨157, true, (23741/125000)⟩, ⟨57, true, (9823/50000)⟩, ⟨468, true, (94601/1000000)⟩, ⟨489, true, (5581/40000)⟩, ⟨248, true, (7109/62500)⟩, ⟨48, true, (42591/250000)⟩, ⟨346, true, (39671/250000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [92, 1, 2, 55, 18], ⟨17, true, (29961/200000)⟩⟩, ⟨.polynomial 17, [54, 50, 53, 51, 16], ⟨457, true, (97109/1000000)⟩⟩, ⟨.polynomial 18, [86, 6, 71, 68, 21], ⟨248, true, (59963/500000)⟩⟩, ⟨.polynomial 19, [14, 49, 72, 51, 19], ⟨278, true, (24991/125000)⟩⟩, ⟨.polynomial 20, [103, 51, 94, 73, 28], ⟨89, true, (55921/200000)⟩⟩, ⟨.polynomial 20, [104, 52, 95, 74, 40], ⟨129, true, (135413/1000000)⟩⟩, ⟨.polynomial 21, [89, 53, 0, 66, 28], ⟨139, true, (148617/1000000)⟩⟩, ⟨.polynomial 22, [86, 53, 77, 11, 29], ⟨479, true, (132997/1000000)⟩⟩]
def state2 : List Endpoint := [⟨479, true, (132997/1000000)⟩, ⟨139, true, (148617/1000000)⟩, ⟨129, true, (135413/1000000)⟩, ⟨89, true, (55921/200000)⟩, ⟨278, true, (24991/125000)⟩, ⟨248, true, (59963/500000)⟩, ⟨457, true, (97109/1000000)⟩, ⟨17, true, (29961/200000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [95, 100, 71, 113, 84, 106, 45], ⟨237, true, (156109/1000000)⟩⟩, ⟨.polynomial 24, [55, 114, 78, 101, 79, 15, 23], ⟨49, true, (21697/62500)⟩⟩, ⟨.polynomial 25, [74, 102, 60, 108, 73, 10, 47], ⟨367, true, (61783/500000)⟩⟩, ⟨.polynomial 26, [92, 99, 65, 113, 8, 102, 36], ⟨46, true, (33017/250000)⟩⟩, ⟨.polynomial 27, [66, 113, 23, 104, 9, 11, 42], ⟨78, true, (77013/500000)⟩⟩, ⟨.polynomial 28, [85, 8, 83, 101, 84, 0, 55], ⟨679, true, (6257/50000)⟩⟩, ⟨.polynomial 29, [109, 89, 102, 101, 108, 91, 58], ⟨368, true, (56993/500000)⟩⟩, ⟨.polynomial 30, [108, 91, 70, 119, 107, 93, 46], ⟨17, true, (194773/1000000)⟩⟩]
def state3 : List Endpoint := [⟨17, true, (194773/1000000)⟩, ⟨368, true, (56993/500000)⟩, ⟨679, true, (6257/50000)⟩, ⟨78, true, (77013/500000)⟩, ⟨46, true, (33017/250000)⟩, ⟨367, true, (61783/500000)⟩, ⟨49, true, (21697/62500)⟩, ⟨237, true, (156109/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [108, 25, 8, 120, 6, 92, 47], ⟨79, true, (204361/1000000)⟩⟩, ⟨.polynomial 32, [73, 93, 70, 95, 72, 94, 48], ⟨167, true, (1163/8000)⟩⟩, ⟨.polynomial 33, [66, 27, 64, 96, 65, 94, 45], ⟨179, true, (79707/500000)⟩⟩, ⟨.polynomial 34, [67, 90, 65, 93, 66, 91, 32], ⟨268, true, (13427/100000)⟩⟩, ⟨.polynomial 35, [116, 91, 82, 119, 115, 14, 52], ⟨16, true, (105729/1000000)⟩⟩, ⟨.polynomial 36, [98, 14, 92, 86, 30, 83, 54], ⟨569, true, (212681/1000000)⟩⟩, ⟨.polynomial 37, [69, 107, 91, 84, 16, 7, 47], ⟨369, true, (4301/31250)⟩⟩, ⟨.polynomial 38, [115, 83, 15, 117, 6, 89, 59], ⟨378, true, (106743/1000000)⟩⟩]
def state4 : List Endpoint := [⟨378, true, (106743/1000000)⟩, ⟨369, true, (4301/31250)⟩, ⟨569, true, (212681/1000000)⟩, ⟨16, true, (105729/1000000)⟩, ⟨268, true, (13427/100000)⟩, ⟨179, true, (79707/500000)⟩, ⟨167, true, (1163/8000)⟩, ⟨79, true, (204361/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨378, true, (106743/1000000)⟩, ⟨369, true, (4301/31250)⟩, ⟨569, true, (212681/1000000)⟩, ⟨16, true, (105729/1000000)⟩, ⟨268, true, (13427/100000)⟩, ⟨179, true, (79707/500000)⟩, ⟨167, true, (1163/8000)⟩, ⟨79, true, (204361/1000000)⟩, ⟨17, true, (194773/1000000)⟩, ⟨368, true, (56993/500000)⟩, ⟨679, true, (6257/50000)⟩, ⟨78, true, (77013/500000)⟩, ⟨46, true, (33017/250000)⟩, ⟨367, true, (61783/500000)⟩, ⟨237, true, (156109/1000000)⟩, ⟨479, true, (132997/1000000)⟩, ⟨129, true, (135413/1000000)⟩, ⟨278, true, (24991/125000)⟩, ⟨248, true, (59963/500000)⟩, ⟨457, true, (97109/1000000)⟩, ⟨157, true, (23741/125000)⟩, ⟨57, true, (9823/50000)⟩, ⟨489, true, (5581/40000)⟩, ⟨48, true, (42591/250000)⟩, ⟨358, true, (16863/125000)⟩, ⟨246, true, (126803/1000000)⟩, ⟨678, false, (11133/62500)⟩, ⟨189, false, (2032288717/4000000000)⟩, ⟨158, false, (70606873631/100000000000)⟩, ⟨134, false, (427912884013/500000000000)⟩, ⟨289, false, (5348597909/6875000000)⟩, ⟨258, false, (304116158583/500000000000)⟩, ⟨125, false, (126110871/156250000)⟩, ⟨249, false, (13032545921/15625000000)⟩, ⟨124, false, (862467927443/1000000000000)⟩, ⟨245, false, (67299825369/125000000000)⟩, ⟨239, false, (253961/500000)⟩, ⟨123, false, (345132999/781250000)⟩, ⟨235, false, (253961/500000)⟩, ⟨89, false, (812533576939/1000000000000)⟩, ⟨49, false, (768748443613/1000000000000)⟩, ⟨45, false, (303510717279/500000000000)⟩, ⟨38, false, (385473714229/687500000000)⟩, ⟨13, false, (117124227357/200000000000)⟩, ⟨35, false, (848339/1000000)⟩, ⟨28, false, (182051047257/343750000000)⟩, ⟨27, false, (279688566507/500000000000)⟩, ⟨24, false, (67464822417/100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (887009203/1562500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (142411632181/250000000000)⟩, ⟨289, true, (347/500)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (117403143211/250000000000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨29, true, (81516268681/500000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (75794833541/200000000000)⟩, ⟨24, true, (310351336099/1000000000000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 18, 20, 21, 22, 25, 26, 28, 30, 32, 34, 39, 40, 41, 44, 46, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 66, 67, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 85, 86, 87, 89, 90, 91, 93, 95, 96, 98, 100, 101, 102, 103, 105, 108, 109, 110, 112, 113, 114, 116, 119, 121, 123, 124, 125, 126, 127, 128, 129] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [84, 15, 65, 80, 83, 53, 39], ⟨247, true, (1797/12500)⟩⟩, ⟨.polynomial 40, [34, 27, 19, 11, 23, 68, 66], ⟨467, false, (86881/500000)⟩⟩, ⟨.polynomial 40, [20, 12, 24, 69, 67, 56, 35], ⟨678, true, (11093/100000)⟩⟩, ⟨.polynomial 41, [61, 16, 27, 57, 66, 54, 29], ⟨345, true, (183501/1000000)⟩⟩, ⟨.polynomial 42, [51, 30, 3, 81, 84, 8, 89], ⟨468, false, (169027/500000)⟩⟩, ⟨.polynomial 43, [94, 53, 85, 70, 90, 27, 44], ⟨247, true, (162863/1000000)⟩⟩, ⟨.polynomial 44, [92, 83, 10], ⟨28, true, (32027/100000)⟩⟩, ⟨.polynomial 45, [51, 28, 68], ⟨37, false, (558879/1000000)⟩⟩]
def state5 : List Endpoint := [⟨37, false, (558879/1000000)⟩, ⟨28, true, (32027/100000)⟩, ⟨247, true, (162863/1000000)⟩, ⟨468, false, (169027/500000)⟩, ⟨345, true, (183501/1000000)⟩, ⟨678, true, (11093/100000)⟩, ⟨467, false, (86881/500000)⟩, ⟨247, true, (1797/12500)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 46, [89, 11, 68], ⟨13, true, (291729/1000000)⟩⟩, ⟨.polynomial 47, [90, 86, 18], ⟨38, true, (149993/500000)⟩⟩, ⟨.polynomial 48, [90, 18, 66], ⟨14, true, (380773/1000000)⟩⟩, ⟨.polynomial 49, [91, 18, 26], ⟨49, true, (215179/500000)⟩⟩, ⟨.polynomial 50, [33, 23, 62], ⟨58, true, (221743/500000)⟩⟩, ⟨.polynomial 51, [27, 82, 74], ⟨235, true, (342109/1000000)⟩⟩, ⟨.polynomial 52, [89, 80, 15], ⟨239, true, (20227/62500)⟩⟩, ⟨.polynomial 53, [85, 81, 17], ⟨259, true, (398681/1000000)⟩⟩]
def state6 : List Endpoint := [⟨259, true, (398681/1000000)⟩, ⟨239, true, (20227/62500)⟩, ⟨235, true, (342109/1000000)⟩, ⟨58, true, (221743/500000)⟩, ⟨49, true, (215179/500000)⟩, ⟨14, true, (380773/1000000)⟩, ⟨38, true, (149993/500000)⟩, ⟨13, true, (291729/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 54, [85, 33, 66], ⟨258, true, (48241/125000)⟩⟩, ⟨.polynomial 55, [85, 84, 23], ⟨127, true, (2651/8000)⟩⟩, ⟨.polynomial 56, [85, 84, 28], ⟨279, true, (15557/50000)⟩⟩, ⟨.polynomial 57, [23, 85, 49], ⟨689, false, (137677/250000)⟩⟩, ⟨.polynomial 58, [37, 50, 68], ⟨279, false, (9701/20000)⟩⟩, ⟨.polynomial 59, [82, 34, 72], ⟨356, true, (154783/500000)⟩⟩, ⟨.polynomial 60, [22, 81, 70], ⟨389, true, (292743/1000000)⟩⟩, ⟨.polynomial 61, [42, 77, 74], ⟨456, true, (283109/1000000)⟩⟩]
def state7 : List Endpoint := [⟨456, true, (283109/1000000)⟩, ⟨389, true, (292743/1000000)⟩, ⟨356, true, (154783/500000)⟩, ⟨279, false, (9701/20000)⟩, ⟨689, false, (137677/250000)⟩, ⟨279, true, (15557/50000)⟩, ⟨127, true, (2651/8000)⟩, ⟨258, true, (48241/125000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 62, [78, 39, 34], ⟨469, true, (351137/1000000)⟩⟩, ⟨.polynomial 63, [45, 75, 74], ⟨158, true, (46991/125000)⟩⟩, ⟨.polynomial 64, [77, 76, 23], ⟨568, true, (29693/100000)⟩⟩, ⟨.polynomial 65, [76, 32, 75], ⟨189, true, (172707/500000)⟩⟩, ⟨.polynomial 66, [18, 20], ⟨378, true, (136099/1000000)⟩⟩, ⟨.polynomial 67, [18, 70], ⟨15, true, (9677/62500)⟩⟩, ⟨.polynomial 68, [28, 25], ⟨478, false, (129761/500000)⟩⟩, ⟨.polynomial 69, [57, 0], ⟨468, false, (119339/500000)⟩⟩]
def state8 : List Endpoint := [⟨468, false, (119339/500000)⟩, ⟨478, false, (129761/500000)⟩, ⟨15, true, (9677/62500)⟩, ⟨378, true, (136099/1000000)⟩, ⟨189, true, (172707/500000)⟩, ⟨568, true, (29693/100000)⟩, ⟨158, true, (46991/125000)⟩, ⟨469, true, (351137/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 70, [4, 12], ⟨169, true, (39867/250000)⟩⟩, ⟨.polynomial 71, [19, 68], ⟨234, true, (162059/1000000)⟩⟩, ⟨.polynomial 72, [16, 71], ⟨137, true, (94137/500000)⟩⟩, ⟨.polynomial 73, [90, 62], ⟨489, true, (70217/500000)⟩⟩, ⟨.polynomial 74, [32], ⟨135, false, (816499/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [83, 104, 115, 123, 27, 111, 8], ⟨368, true, (67289/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [83, 42, 115, 124, 27, 111, 93], ⟨146, true, (377677/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [84, 43, 116, 125, 119, 33, 92], ⟨467, true, (26317/250000)⟩⟩]
def state9 : List Endpoint := [⟨467, true, (26317/250000)⟩, ⟨146, true, (377677/1000000)⟩, ⟨368, true, (67289/500000)⟩, ⟨135, false, (816499/1000000)⟩, ⟨489, true, (70217/500000)⟩, ⟨137, true, (94137/500000)⟩, ⟨234, true, (162059/1000000)⟩, ⟨169, true, (39867/250000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [83, 100, 43, 121, 63, 103, 95], ⟨468, true, (134823/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [83, 3, 118, 122, 123, 28], ⟨56, true, (188671/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [84, 4, 119, 123, 12, 104, 16], ⟨156, true, (259983/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [84, 62, 64, 123, 120, 2, 16], ⟨678, true, (137779/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,8, false⟩, [84, 59, 51, 124, 37, 62, 109], ⟨278, true, (44807/200000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 3,8, false⟩, [85, 60, 52, 125, 35, 108, 22], ⟨378, true, (152973/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 2,4, true⟩, [84, 107, 115, 60, 12, 81], ⟨247, false, (155783/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,8, true⟩, [85, 108, 116, 61, 30, 71], ⟨578, true, (95363/1000000)⟩⟩]
def state10 : List Endpoint := [⟨578, true, (95363/1000000)⟩, ⟨247, false, (155783/500000)⟩, ⟨378, true, (152973/1000000)⟩, ⟨278, true, (44807/200000)⟩, ⟨678, true, (137779/1000000)⟩, ⟨156, true, (259983/1000000)⟩, ⟨56, true, (188671/1000000)⟩, ⟨468, true, (134823/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def kept11 : List Endpoint := [⟨578, true, (95363/1000000)⟩, ⟨247, false, (155783/500000)⟩, ⟨378, true, (152973/1000000)⟩, ⟨278, true, (44807/200000)⟩, ⟨678, true, (137779/1000000)⟩, ⟨156, true, (259983/1000000)⟩, ⟨56, true, (188671/1000000)⟩, ⟨467, true, (26317/250000)⟩, ⟨146, true, (377677/1000000)⟩, ⟨135, false, (816499/1000000)⟩, ⟨489, true, (70217/500000)⟩, ⟨137, true, (94137/500000)⟩, ⟨234, true, (162059/1000000)⟩, ⟨169, true, (39867/250000)⟩, ⟨468, false, (119339/500000)⟩, ⟨189, true, (172707/500000)⟩, ⟨469, true, (351137/1000000)⟩, ⟨456, true, (283109/1000000)⟩, ⟨389, true, (292743/1000000)⟩, ⟨356, true, (154783/500000)⟩, ⟨279, false, (9701/20000)⟩, ⟨279, true, (15557/50000)⟩, ⟨259, true, (398681/1000000)⟩, ⟨239, true, (20227/62500)⟩, ⟨49, true, (215179/500000)⟩, ⟨14, true, (380773/1000000)⟩, ⟨13, true, (291729/1000000)⟩, ⟨247, true, (162863/1000000)⟩, ⟨345, true, (183501/1000000)⟩, ⟨369, true, (4301/31250)⟩, ⟨179, true, (79707/500000)⟩, ⟨46, true, (33017/250000)⟩, ⟨479, true, (132997/1000000)⟩, ⟨129, true, (135413/1000000)⟩, ⟨248, true, (59963/500000)⟩, ⟨157, true, (23741/125000)⟩, ⟨246, true, (126803/1000000)⟩, ⟨678, false, (11133/62500)⟩, ⟨189, false, (2032288717/4000000000)⟩, ⟨158, false, (70606873631/100000000000)⟩, ⟨134, false, (427912884013/500000000000)⟩, ⟨289, false, (5348597909/6875000000)⟩, ⟨258, false, (304116158583/500000000000)⟩, ⟨125, false, (126110871/156250000)⟩, ⟨249, false, (13032545921/15625000000)⟩, ⟨124, false, (862467927443/1000000000000)⟩, ⟨245, false, (67299825369/125000000000)⟩, ⟨239, false, (253961/500000)⟩, ⟨123, false, (345132999/781250000)⟩, ⟨235, false, (253961/500000)⟩, ⟨89, false, (812533576939/1000000000000)⟩, ⟨49, false, (768748443613/1000000000000)⟩, ⟨45, false, (303510717279/500000000000)⟩, ⟨13, false, (117124227357/200000000000)⟩, ⟨28, false, (182051047257/343750000000)⟩, ⟨24, false, (67464822417/100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (887009203/1562500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (142411632181/250000000000)⟩, ⟨289, true, (347/500)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (117403143211/250000000000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨29, true, (81516268681/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (75794833541/200000000000)⟩]
theorem retainChecked11 : references state10 [0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15, 16, 20, 23, 24, 25, 26, 27, 29, 32, 33, 36, 37, 39, 42, 44, 49, 53, 60, 63, 64, 66, 68, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 93, 95, 96, 97, 99, 100, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 127, 128, 129, 131, 134, 135, 136] = some kept11 := by decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [48, 65, 73, 80, 34, 68, 60], ⟨468, true, (4307/31250)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [49, 66, 74, 81, 22, 65, 31], ⟨679, true, (152903/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [50, 67, 75, 82, 72, 20, 17], ⟨689, true, (194151/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [50, 32, 74, 83, 91, 29, 86], ⟨16, true, (129387/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [49, 12, 77, 40, 26, 66, 63], ⟨569, true, (113429/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [49, 21, 76, 41, 83, 38], ⟨126, true, (97967/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [50, 38, 27, 33, 94, 31, 89], ⟨17, true, (50087/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,9, true⟩, [51, 39, 28, 34, 51], ⟨479, false, (4501/12500)⟩⟩]
def state11 : List Endpoint := [⟨479, false, (4501/12500)⟩, ⟨17, true, (50087/250000)⟩, ⟨126, true, (97967/1000000)⟩, ⟨569, true, (113429/500000)⟩, ⟨16, true, (129387/1000000)⟩, ⟨689, true, (194151/500000)⟩, ⟨679, true, (152903/1000000)⟩, ⟨468, true, (4307/31250)⟩] ++ kept11
theorem checked11 : replayWithCorners facts clauses kept11 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [51, 13, 2, 83, 20, 36, 77], ⟨346, true, (105813/500000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 0,4, false⟩, [29, 7, 80, 81, 64, 93, 33], ⟨46, false, (315599/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,4, false⟩, [30, 8, 81, 82, 37, 87], ⟨246, true, (2567/15625)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,8, false⟩, [31, 9, 82, 83, 14, 81], ⟨268, true, (176017/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 3,8, false⟩, [32, 10, 83, 84, 91, 14, 30], ⟨368, true, (35699/250000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 4,9, true⟩, [33, 11, 84, 85, 57, 5], ⟨469, false, (7291/12500)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 8,9, true⟩, [55, 11, 85, 2, 55], ⟨689, false, (508961/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,9, false⟩, [56, 71, 36, 18, 92, 25], ⟨479, true, (1113/8000)⟩⟩]
def state12 : List Endpoint := [⟨479, true, (1113/8000)⟩, ⟨689, false, (508961/1000000)⟩, ⟨469, false, (7291/12500)⟩, ⟨368, true, (35699/250000)⟩, ⟨268, true, (176017/1000000)⟩, ⟨246, true, (2567/15625)⟩, ⟨46, false, (315599/1000000)⟩, ⟨346, true, (105813/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [25, 51, 27, 82, 84, 79, 76], ⟨478, true, (22837/200000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,4, false⟩, [3, 15, 1, 24, 6, 94], ⟨247, true, (41109/250000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,8, false⟩, [4, 16, 2, 25, 52, 6, 88], ⟨278, true, (236911/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [58, 76, 19, 54, 25, 15, 101], ⟨67, true, (22103/200000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [59, 77, 20, 55, 39, 85, 7], ⟨367, true, (134919/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 2,3, false⟩, [59, 77, 51, 78, 102, 100, 44], ⟨237, true, (84631/500000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 4,5, false⟩, [7, 78, 20, 26, 39, 85, 84], ⟨457, true, (127737/1000000)⟩⟩, ⟨.polynomial 75, [3, 81], ⟨35, true, (142073/200000)⟩⟩]
def state13 : List Endpoint := [⟨35, true, (142073/200000)⟩, ⟨457, true, (127737/1000000)⟩, ⟨237, true, (84631/500000)⟩, ⟨367, true, (134919/1000000)⟩, ⟨67, true, (22103/200000)⟩, ⟨278, true, (236911/1000000)⟩, ⟨247, true, (41109/250000)⟩, ⟨478, true, (22837/200000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨35, true, (142073/200000)⟩, ⟨457, true, (127737/1000000)⟩, ⟨237, true, (84631/500000)⟩, ⟨367, true, (134919/1000000)⟩, ⟨67, true, (22103/200000)⟩, ⟨278, true, (236911/1000000)⟩, ⟨247, true, (41109/250000)⟩, ⟨478, true, (22837/200000)⟩, ⟨479, true, (1113/8000)⟩, ⟨689, false, (508961/1000000)⟩, ⟨368, true, (35699/250000)⟩, ⟨246, true, (2567/15625)⟩, ⟨46, false, (315599/1000000)⟩, ⟨346, true, (105813/500000)⟩, ⟨17, true, (50087/250000)⟩, ⟨569, true, (113429/500000)⟩, ⟨16, true, (129387/1000000)⟩, ⟨679, true, (152903/1000000)⟩, ⟨468, true, (4307/31250)⟩, ⟨578, true, (95363/1000000)⟩, ⟨247, false, (155783/500000)⟩, ⟨378, true, (152973/1000000)⟩, ⟨678, true, (137779/1000000)⟩, ⟨467, true, (26317/250000)⟩, ⟨146, true, (377677/1000000)⟩, ⟨234, true, (162059/1000000)⟩, ⟨169, true, (39867/250000)⟩, ⟨468, false, (119339/500000)⟩, ⟨189, true, (172707/500000)⟩, ⟨239, true, (20227/62500)⟩, ⟨46, true, (33017/250000)⟩, ⟨678, false, (11133/62500)⟩, ⟨134, false, (427912884013/500000000000)⟩, ⟨289, false, (5348597909/6875000000)⟩, ⟨258, false, (304116158583/500000000000)⟩, ⟨249, false, (13032545921/15625000000)⟩, ⟨124, false, (862467927443/1000000000000)⟩, ⟨245, false, (67299825369/125000000000)⟩, ⟨239, false, (253961/500000)⟩, ⟨123, false, (345132999/781250000)⟩, ⟨235, false, (253961/500000)⟩, ⟨89, false, (812533576939/1000000000000)⟩, ⟨49, false, (768748443613/1000000000000)⟩, ⟨45, false, (303510717279/500000000000)⟩, ⟨13, false, (117124227357/200000000000)⟩, ⟨28, false, (182051047257/343750000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (887009203/1562500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (142411632181/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (117403143211/250000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨29, true, (81516268681/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨25, true, (75794833541/200000000000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 22, 23, 24, 25, 26, 28, 31, 32, 36, 37, 38, 39, 47, 55, 61, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 98, 99, 100, 106, 107, 108, 109, 110, 111, 113] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 76, [59, 23], ⟨124, true, (352559/500000)⟩⟩, ⟨.polynomial 77, [60, 24], ⟨249, true, (352559/500000)⟩⟩, ⟨.polynomial 0, [61, 24], ⟨289, true, (737629/1000000)⟩⟩, ⟨.polynomial 78, [71, 33, 14], ⟨24, true, (97339/250000)⟩⟩, ⟨.polynomial 79, [72, 8, 63], ⟨27, true, (59303/200000)⟩⟩, ⟨.polynomial 80, [71, 35, 18], ⟨34, true, (218347/500000)⟩⟩, ⟨.polynomial 81, [71, 20, 55], ⟨14, true, (96587/250000)⟩⟩, ⟨.polynomial 82, [9, 67, 61], ⟨235, true, (177631/500000)⟩⟩]
def state14 : List Endpoint := [⟨235, true, (177631/500000)⟩, ⟨14, true, (96587/250000)⟩, ⟨34, true, (218347/500000)⟩, ⟨27, true, (59303/200000)⟩, ⟨24, true, (97339/250000)⟩, ⟨289, true, (737629/1000000)⟩, ⟨249, true, (352559/500000)⟩, ⟨124, true, (352559/500000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 83, [14, 68, 9], ⟨245, true, (385173/1000000)⟩⟩, ⟨.polynomial 84, [44, 20, 67], ⟨469, false, (115359/200000)⟩⟩, ⟨.polynomial 85, [71, 68, 25], ⟨259, true, (206429/500000)⟩⟩, ⟨.polynomial 86, [70, 69, 28], ⟨279, true, (338903/1000000)⟩⟩, ⟨.polynomial 1, [45, 0, 58], ⟨278, false, (13843/40000)⟩⟩, ⟨.polynomial 1, [46, 18, 59], ⟨279, false, (448067/1000000)⟩⟩, ⟨.polynomial 87, [68, 17, 62], ⟨356, true, (320919/1000000)⟩⟩, ⟨.polynomial 88, [36, 67, 61], ⟨389, true, (338973/1000000)⟩⟩]
def state15 : List Endpoint := [⟨389, true, (338973/1000000)⟩, ⟨356, true, (320919/1000000)⟩, ⟨279, false, (448067/1000000)⟩, ⟨278, false, (13843/40000)⟩, ⟨279, true, (338903/1000000)⟩, ⟨259, true, (206429/500000)⟩, ⟨469, false, (115359/200000)⟩, ⟨245, true, (385173/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 89, [17, 39, 64], ⟨456, true, (65201/200000)⟩⟩, ⟨.polynomial 90, [66, 24, 64], ⟨148, true, (60037/200000)⟩⟩, ⟨.polynomial 91, [41, 26, 35], ⟨469, true, (24831/62500)⟩⟩, ⟨.polynomial 92, [67, 38, 41], ⟨568, true, (163071/500000)⟩⟩, ⟨.polynomial 93, [15, 78, 87, 79, 6], ⟨26, true, (47691/500000)⟩⟩, ⟨.polynomial 94, [23, 79, 50, 80, 7], ⟨236, true, (3197/31250)⟩⟩, ⟨.polynomial 95, [28, 80, 20, 81, 8], ⟨246, true, (180483/1000000)⟩⟩, ⟨.polynomial 96, [82, 20, 81, 28, 9], ⟨268, true, (202273/1000000)⟩⟩]
def state16 : List Endpoint := [⟨268, true, (202273/1000000)⟩, ⟨246, true, (180483/1000000)⟩, ⟨236, true, (3197/31250)⟩, ⟨26, true, (47691/500000)⟩, ⟨568, true, (163071/500000)⟩, ⟨469, true, (24831/62500)⟩, ⟨148, true, (60037/200000)⟩, ⟨456, true, (65201/200000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 10, [49, 6, 23, 80, 56], ⟨248, true, (66733/500000)⟩⟩, ⟨.polynomial 11, [0, 75, 23, 76, 62], ⟨489, true, (36213/250000)⟩⟩, ⟨.polynomial 13, [95, 80, 26, 86, 66], ⟨57, true, (6233/31250)⟩⟩, ⟨.polynomial 15, [31, 45, 90, 50, 58], ⟨46, true, (140469/1000000)⟩⟩, ⟨.polynomial 97, [5, 54, 86, 52, 18], ⟨126, true, (110793/1000000)⟩⟩, ⟨.polynomial 98, [88, 47, 5, 52, 60], ⟨246, true, (95747/500000)⟩⟩, ⟨.polynomial 99, [25, 37, 95, 35, 50], ⟨78, true, (35877/200000)⟩⟩, ⟨.polynomial 100, [90, 38, 36, 54, 62], ⟨247, true, (99811/500000)⟩⟩]
def state17 : List Endpoint := [⟨247, true, (99811/500000)⟩, ⟨78, true, (35877/200000)⟩, ⟨246, true, (95747/500000)⟩, ⟨126, true, (110793/1000000)⟩, ⟨46, true, (140469/1000000)⟩, ⟨57, true, (6233/31250)⟩, ⟨489, true, (36213/250000)⟩, ⟨248, true, (66733/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 101, [0, 78, 20, 39, 19], ⟨479, true, (82731/500000)⟩⟩, ⟨.polynomial 102, [96, 40, 2, 51, 64], ⟨48, true, (49603/250000)⟩⟩, ⟨.polynomial 103, [90, 14, 44, 85, 61], ⟨358, true, (182719/1000000)⟩⟩, ⟨.polynomial 20, [102, 63, 99, 32, 76], ⟨129, true, (38433/250000)⟩⟩, ⟨.polynomial 23, [28, 101, 90, 32, 96, 30, 79], ⟨237, true, (36197/200000)⟩⟩, ⟨.polynomial 104, [96, 3, 42, 9, 13, 102, 68], ⟨24, true, (19801/50000)⟩⟩, ⟨.polynomial 24, [84, 0, 35, 103, 26, 4, 25], ⟨49, true, (498943/1000000)⟩⟩, ⟨.polynomial 25, [24, 104, 87, 33, 93, 11, 82], ⟨367, true, (17199/125000)⟩⟩]
def state18 : List Endpoint := [⟨367, true, (17199/125000)⟩, ⟨49, true, (498943/1000000)⟩, ⟨24, true, (19801/50000)⟩, ⟨237, true, (36197/200000)⟩, ⟨129, true, (38433/250000)⟩, ⟨358, true, (182719/1000000)⟩, ⟨48, true, (49603/250000)⟩, ⟨479, true, (82731/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨367, true, (17199/125000)⟩, ⟨49, true, (498943/1000000)⟩, ⟨237, true, (36197/200000)⟩, ⟨129, true, (38433/250000)⟩, ⟨358, true, (182719/1000000)⟩, ⟨48, true, (49603/250000)⟩, ⟨479, true, (82731/500000)⟩, ⟨246, true, (95747/500000)⟩, ⟨126, true, (110793/1000000)⟩, ⟨57, true, (6233/31250)⟩, ⟨489, true, (36213/250000)⟩, ⟨248, true, (66733/500000)⟩, ⟨268, true, (202273/1000000)⟩, ⟨236, true, (3197/31250)⟩, ⟨26, true, (47691/500000)⟩, ⟨469, true, (24831/62500)⟩, ⟨148, true, (60037/200000)⟩, ⟨456, true, (65201/200000)⟩, ⟨389, true, (338973/1000000)⟩, ⟨356, true, (320919/1000000)⟩, ⟨279, true, (338903/1000000)⟩, ⟨259, true, (206429/500000)⟩, ⟨469, false, (115359/200000)⟩, ⟨245, true, (385173/1000000)⟩, ⟨235, true, (177631/500000)⟩, ⟨14, true, (96587/250000)⟩, ⟨289, true, (737629/1000000)⟩, ⟨124, true, (352559/500000)⟩, ⟨457, true, (127737/1000000)⟩, ⟨478, true, (22837/200000)⟩, ⟨689, false, (508961/1000000)⟩, ⟨46, false, (315599/1000000)⟩, ⟨16, true, (129387/1000000)⟩, ⟨468, true, (4307/31250)⟩, ⟨378, true, (152973/1000000)⟩, ⟨678, true, (137779/1000000)⟩, ⟨467, true, (26317/250000)⟩, ⟨189, true, (172707/500000)⟩, ⟨678, false, (11133/62500)⟩, ⟨289, false, (5348597909/6875000000)⟩, ⟨258, false, (304116158583/500000000000)⟩, ⟨249, false, (13032545921/15625000000)⟩, ⟨124, false, (862467927443/1000000000000)⟩, ⟨245, false, (67299825369/125000000000)⟩, ⟨239, false, (253961/500000)⟩, ⟨123, false, (345132999/781250000)⟩, ⟨235, false, (253961/500000)⟩, ⟨49, false, (768748443613/1000000000000)⟩, ⟨45, false, (303510717279/500000000000)⟩, ⟨13, false, (117124227357/200000000000)⟩, ⟨28, false, (182051047257/343750000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (887009203/1562500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (142411632181/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (117403143211/250000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨25, true, (75794833541/200000000000)⟩]
theorem retainChecked19 : references state18 [0, 1, 3, 4, 5, 6, 7, 10, 11, 13, 14, 15, 16, 18, 19, 21, 22, 23, 24, 25, 28, 29, 30, 31, 32, 33, 37, 39, 41, 47, 49, 52, 56, 58, 61, 62, 63, 68, 71, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 109] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 105, [61, 67, 16, 69, 60, 32, 31], ⟨138, true, (294447/1000000)⟩⟩, ⟨.polynomial 30, [26, 65, 55, 71, 69, 67, 44], ⟨17, true, (42663/200000)⟩⟩, ⟨.polynomial 31, [70, 23, 8, 72, 3, 66, 45], ⟨79, true, (136983/500000)⟩⟩, ⟨.polynomial 106, [55, 27, 37, 69, 2, 67, 43], ⟨137, true, (217451/1000000)⟩⟩, ⟨.polynomial 107, [40, 25, 10, 69, 19, 68, 47], ⟨679, true, (177929/1000000)⟩⟩, ⟨.polynomial 33, [57, 26, 56, 71, 42, 69, 45], ⟨179, true, (93873/500000)⟩⟩, ⟨.polynomial 108, [65, 68, 63, 27, 25, 9, 50], ⟨156, true, (69167/250000)⟩⟩, ⟨.polynomial 109, [58, 14, 33, 43, 27, 40, 29], ⟨278, true, (61619/250000)⟩⟩]
def state19 : List Endpoint := [⟨278, true, (61619/250000)⟩, ⟨156, true, (69167/250000)⟩, ⟨179, true, (93873/500000)⟩, ⟨679, true, (177929/1000000)⟩, ⟨137, true, (217451/1000000)⟩, ⟨79, true, (136983/500000)⟩, ⟨17, true, (42663/200000)⟩, ⟨138, true, (294447/1000000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 41, [64, 8, 12, 44, 68, 61, 46], ⟨345, true, (57093/250000)⟩⟩, ⟨.polynomial 110, [32, 60, 64, 1, 30, 38, 50], ⟨578, true, (31737/250000)⟩⟩, ⟨.polynomial 111, [17, 61, 46, 36, 73, 20, 40], ⟨247, true, (107011/500000)⟩⟩, ⟨.polynomial 44, [25, 78, 23], ⟨28, true, (78131/200000)⟩⟩, ⟨.polynomial 48, [80, 10, 66], ⟨14, true, (79863/200000)⟩⟩, ⟨.polynomial 51, [15, 77, 71], ⟨235, true, (73397/200000)⟩⟩, ⟨.polynomial 112, [56, 21, 22], ⟨146, false, (560181/1000000)⟩⟩, ⟨.polynomial 113, [4, 35, 21], ⟨249, true, (718387/1000000)⟩⟩]
def state20 : List Endpoint := [⟨249, true, (718387/1000000)⟩, ⟨146, false, (560181/1000000)⟩, ⟨235, true, (73397/200000)⟩, ⟨14, true, (79863/200000)⟩, ⟨28, true, (78131/200000)⟩, ⟨247, true, (107011/500000)⟩, ⟨578, true, (31737/250000)⟩, ⟨345, true, (57093/250000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 114, [81, 24, 9], ⟨125, true, (480461/1000000)⟩⟩, ⟨.polynomial 56, [80, 79, 12], ⟨279, true, (363929/1000000)⟩⟩, ⟨.polynomial 58, [0, 57, 69], ⟨278, false, (321049/1000000)⟩⟩, ⟨.polynomial 58, [11, 58, 70], ⟨279, false, (219251/500000)⟩⟩, ⟨.polynomial 62, [56, 26, 15], ⟨469, true, (448659/1000000)⟩⟩, ⟨.polynomial 64, [74, 11, 56], ⟨568, true, (357727/1000000)⟩⟩, ⟨.polynomial 65, [74, 16, 73], ⟨189, true, (186873/500000)⟩⟩, ⟨.polynomial 71, [9, 66], ⟨234, true, (173843/1000000)⟩⟩]
def state21 : List Endpoint := [⟨234, true, (173843/1000000)⟩, ⟨189, true, (186873/500000)⟩, ⟨568, true, (357727/1000000)⟩, ⟨469, true, (448659/1000000)⟩, ⟨279, false, (219251/500000)⟩, ⟨278, false, (321049/1000000)⟩, ⟨279, true, (363929/1000000)⟩, ⟨125, true, (480461/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨234, true, (173843/1000000)⟩, ⟨189, true, (186873/500000)⟩, ⟨568, true, (357727/1000000)⟩, ⟨469, true, (448659/1000000)⟩, ⟨279, false, (219251/500000)⟩, ⟨278, false, (321049/1000000)⟩, ⟨279, true, (363929/1000000)⟩, ⟨125, true, (480461/1000000)⟩, ⟨249, true, (718387/1000000)⟩, ⟨146, false, (560181/1000000)⟩, ⟨14, true, (79863/200000)⟩, ⟨28, true, (78131/200000)⟩, ⟨247, true, (107011/500000)⟩, ⟨345, true, (57093/250000)⟩, ⟨679, true, (177929/1000000)⟩, ⟨137, true, (217451/1000000)⟩, ⟨79, true, (136983/500000)⟩, ⟨237, true, (36197/200000)⟩, ⟨129, true, (38433/250000)⟩, ⟨48, true, (49603/250000)⟩, ⟨479, true, (82731/500000)⟩, ⟨246, true, (95747/500000)⟩, ⟨126, true, (110793/1000000)⟩, ⟨57, true, (6233/31250)⟩, ⟨248, true, (66733/500000)⟩, ⟨268, true, (202273/1000000)⟩, ⟨236, true, (3197/31250)⟩, ⟨26, true, (47691/500000)⟩, ⟨148, true, (60037/200000)⟩, ⟨456, true, (65201/200000)⟩, ⟨389, true, (338973/1000000)⟩, ⟨289, true, (737629/1000000)⟩, ⟨124, true, (352559/500000)⟩, ⟨457, true, (127737/1000000)⟩, ⟨478, true, (22837/200000)⟩, ⟨16, true, (129387/1000000)⟩, ⟨289, false, (5348597909/6875000000)⟩, ⟨249, false, (13032545921/15625000000)⟩, ⟨123, false, (345132999/781250000)⟩, ⟨235, false, (253961/500000)⟩, ⟨49, false, (768748443613/1000000000000)⟩, ⟨45, false, (303510717279/500000000000)⟩, ⟨13, false, (117124227357/200000000000)⟩, ⟨28, false, (182051047257/343750000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (887009203/1562500000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 15, 19, 20, 21, 26, 27, 29, 30, 31, 32, 33, 35, 36, 37, 38, 40, 41, 42, 50, 51, 52, 53, 56, 63, 65, 69, 70, 71, 72, 73, 74, 75, 76, 78, 80, 81, 82, 83, 84, 86, 87, 88, 91, 92, 93] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 115, [29, 9], ⟨145, true, (147489/1000000)⟩⟩, ⟨.polynomial 116, [0], ⟨134, false, (852511/1000000)⟩⟩, ⟨.polynomial 74, [15], ⟨135, false, (192907/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [46, 28, 58, 30, 13, 35, 31], ⟨146, true, (409153/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [47, 29, 59, 31, 60, 16, 38], ⟨467, true, (118067/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [47, 53, 40, 62, 24, 56, 33], ⟨468, true, (71321/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [47, 39, 29, 62, 61, 0, 8], ⟨678, true, (149869/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,8, false⟩, [47, 27, 23, 63, 18, 31, 38], ⟨278, true, (261911/1000000)⟩⟩]
def state22 : List Endpoint := [⟨278, true, (261911/1000000)⟩, ⟨678, true, (149869/1000000)⟩, ⟨468, true, (71321/500000)⟩, ⟨467, true, (118067/1000000)⟩, ⟨146, true, (409153/1000000)⟩, ⟨135, false, (192907/250000)⟩, ⟨134, false, (852511/1000000)⟩, ⟨145, true, (147489/1000000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 5,1, false⟩, [47, 57, 62, 25, 15, 58], ⟨157, true, (95957/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [47, 57, 31, 35, 40, 39, 10], ⟨689, true, (430949/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [47, 13, 62, 31, 42, 28], ⟨126, true, (22783/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,9, true⟩, [48, 31, 17, 23, 48], ⟨479, false, (64033/250000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,4, false⟩, [16, 26, 64, 65, 24, 20], ⟨246, true, (791/4000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,8, false⟩, [17, 27, 65, 66, 5, 44], ⟨268, true, (52997/250000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 4,9, true⟩, [18, 28, 66, 67, 51, 2], ⟨469, false, (534611/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 7,8, false⟩, [19, 29, 67, 68, 20, 59], ⟨678, false, (82573/500000)⟩⟩]
def state23 : List Endpoint := [⟨678, false, (82573/500000)⟩, ⟨469, false, (534611/1000000)⟩, ⟨268, true, (52997/250000)⟩, ⟨246, true, (791/4000)⟩, ⟨479, false, (64033/250000)⟩, ⟨126, true, (22783/200000)⟩, ⟨689, true, (430949/1000000)⟩, ⟨157, true, (95957/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨678, false, (82573/500000)⟩, ⟨469, false, (534611/1000000)⟩, ⟨268, true, (52997/250000)⟩, ⟨246, true, (791/4000)⟩, ⟨126, true, (22783/200000)⟩, ⟨689, true, (430949/1000000)⟩, ⟨157, true, (95957/500000)⟩, ⟨278, true, (261911/1000000)⟩, ⟨678, true, (149869/1000000)⟩, ⟨467, true, (118067/1000000)⟩, ⟨146, true, (409153/1000000)⟩, ⟨135, false, (192907/250000)⟩, ⟨134, false, (852511/1000000)⟩, ⟨234, true, (173843/1000000)⟩, ⟨279, true, (363929/1000000)⟩, ⟨249, true, (718387/1000000)⟩, ⟨679, true, (177929/1000000)⟩, ⟨137, true, (217451/1000000)⟩, ⟨479, true, (82731/500000)⟩, ⟨248, true, (66733/500000)⟩, ⟨148, true, (60037/200000)⟩, ⟨289, true, (737629/1000000)⟩, ⟨289, false, (5348597909/6875000000)⟩, ⟨249, false, (13032545921/15625000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 5, 6, 7, 8, 9, 11, 12, 13, 14, 16, 22, 24, 30, 31, 36, 40, 44, 47, 52, 53, 60, 61, 62, 63, 65, 67, 68, 69] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(2,8,9), 6, 2,4, true⟩, [22, 5, 30, 2, 19, 23], ⟨246, false, (128197/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 2,4, true⟩, [23, 25, 15, 8, 20, 24], ⟨247, false, (35221/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [13, 8, 19, 30, 31, 29, 22], ⟨478, true, (11797/100000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,4, false⟩, [4, 19, 21, 12, 6, 18], ⟨247, true, (13741/62500)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,8, false⟩, [5, 20, 22, 13, 23, 6, 25], ⟨278, true, (58239/200000)⟩⟩, ⟨.polynomial 0, [36, 13], ⟨289, true, (749719/1000000)⟩⟩, ⟨.polynomial 117, [9, 10, 16], ⟨124, true, (360409/500000)⟩⟩, ⟨.polynomial 118, [3, 21, 25], ⟨249, true, (749247/1000000)⟩⟩]
def state24 : List Endpoint := [⟨249, true, (749247/1000000)⟩, ⟨124, true, (360409/500000)⟩, ⟨289, true, (749719/1000000)⟩, ⟨278, true, (58239/200000)⟩, ⟨247, true, (13741/62500)⟩, ⟨478, true, (11797/100000)⟩, ⟨247, false, (35221/125000)⟩, ⟨246, false, (128197/500000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 1, [30, 3, 32], ⟨279, false, (393783/1000000)⟩⟩, ⟨.polynomial 90, [35, 6, 34], ⟨148, true, (30397/100000)⟩⟩, ⟨.polynomial 95, [6, 40, 2, 41, 1], ⟨246, true, (228873/1000000)⟩⟩, ⟨.polynomial 96, [42, 5, 41, 6, 2], ⟨268, true, (245833/1000000)⟩⟩, ⟨.polynomial 10, [25, 2, 5, 41, 24], ⟨248, true, (70309/500000)⟩⟩, ⟨.polynomial 119, [2, 10, 0, 22, 11], ⟨468, true, (77373/500000)⟩⟩, ⟨.polynomial 98, [45, 0, 2, 23, 14], ⟨246, true, (52579/200000)⟩⟩]
def state25 : List Endpoint := [⟨246, true, (52579/200000)⟩, ⟨468, true, (77373/500000)⟩, ⟨248, true, (70309/500000)⟩, ⟨268, true, (245833/1000000)⟩, ⟨246, true, (228873/1000000)⟩, ⟨148, true, (30397/100000)⟩, ⟨279, false, (393783/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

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
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : False := by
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
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
  have hkept11 := retain_endpoints hstate10 retainChecked11
  have hstate11 := replayWithCorners_sound hs hx hr hkept11 checked11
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
  have hkept24 := retain_endpoints hstate23 retainChecked24
  have hstate24 := replayWithCorners_sound hs hx hr hkept24 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  exact false_of_endpoints (index := areaIndex (2,4,6))
    (l := 0) (u := 14) (low := (52579/200000)) (high := (128197/500000))
    hstate25 (by decide +kernel) (by decide +kernel) (by norm_num)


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
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : False := by
  have hbox := BoundsRpppmp.bounds_hold p hc  hEHQ hACP hAPR hBHP hBPS
  exact Stage0.excluded p hc hbox hEHQ hACP hAPR hBHP hBPS hCFQ hHQR hQRS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowx.Rpppmppmp
