module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.CRHA
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.CRHABoundsRpmpmm

/-! The scalar contradiction of the HA/CR route Rpmpmmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.CR_HA.Rpmpmmm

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

open MixedSigns.CR_HA (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (7,9,8) false, Bracket.fact (5,7,2) false, Bracket.fact (2,7,8) false, Bracket.fact (6,8,9) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (4,1,7) true, Bracket.fact (4,1,6) true, Bracket.fact (3,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,5,6) true, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,6,8) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) true, Bracket.fact (0,5,6) true, Bracket.fact (0,4,7) false, Bracket.fact (0,6,9) true, Bracket.fact (0,7,8) false, Bracket.fact (2,4,7) false, Bracket.fact (2,6,9) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 2)
    (hbox : BoundsRpmpmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hAQR : OrientHolds false (Bracket.eval W (0,7,8)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) true :: Bracket.fact (0,4,7) false :: Bracket.fact (0,6,9) true :: Bracket.fact (0,7,8) false :: Bracket.fact (2,4,7) false :: Bracket.fact (2,6,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) true hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) false hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,9) true hAPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,8) false hAQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) false hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, base_holds p hc⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,4,6) true) := by
    apply Bracket.fact_intro (0,4,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 0 4 6 false
            [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6])] ((-29787819/800000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,4,6) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,5,7) false) := by
    apply Bracket.fact_intro (0,5,7) false
    have hl := p.domain.abs_clearance (a := 0) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 0 5 7 true
            [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8])] ((-46034511061/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,5,7) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,6,8) false) := by
    apply Bracket.fact_intro (0,6,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 0 6 8 true
            [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10])] ((-68775502943/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,6,8) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-30054894499/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,7,9) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,4,6) true) := by
    apply Bracket.fact_intro (2,4,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 2 4 6 false
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((-26687010949/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,4,6) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,5,6) true) := by
    apply Bracket.fact_intro (2,5,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 2 5 6 false
            [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1])] ((-6375503621/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,5,6) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((6226190819/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,1,6) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-74565607589/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,1,7) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-50587521681/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,6,8) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((-8017188011/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,7,9) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-308797/1000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (3,5,6) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (3,6,9) false) := by
    apply Bracket.fact_intro (3,6,9) false
    have hl := p.domain.abs_clearance (a := 3) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 3 6 9 true
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((11133146363/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb12 := (Bracket.fact (3,6,9) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-42397039/400000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (4,1,6) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (4,1,7) true) := by
    apply Bracket.fact_intro (4,1,7) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 4 1 7 false
            [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8])] ((-31796109/250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (4,1,7) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-51481354453/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb15 := (Bracket.fact (4,6,9) false) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-33592042163/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb16 := (Bracket.fact (4,7,9) false) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-263295602281/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb17 := (Bracket.fact (5,6,8) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-15813567921/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb18 := (Bracket.fact (5,7,8) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-6211130137/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb19 := (Bracket.fact (6,8,9) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  let tb22 := (Bracket.fact (7,9,8) false) :: (Bracket.fact (5,7,2) false) :: (Bracket.fact (2,7,8) false) :: tb19
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨1, .hull 4, .central true, .hull 3, false, false⟩, ⟨3, .central true, .hull 3, .hull 4, false, false⟩]) ht19 (by rfl)
  exact ht22

def seeds : List Endpoint := [⟨189, false, (216740047651/500000000000)⟩, ⟨149, false, (5741088727/20000000000)⟩, ⟨134, false, (437818690271/500000000000)⟩, ⟨289, false, (438213/500000)⟩, ⟨129, false, (365093/1000000)⟩, ⟨258, false, (162051822553/200000000000)⟩, ⟨125, false, (20303684911/25000000000)⟩, ⟨248, false, (326718904623/500000000000)⟩, ⟨124, false, (219038673991/250000000000)⟩, ⟨245, false, (605647088693/1000000000000)⟩, ⟨89, false, (17510832907/20000000000)⟩, ⟨68, false, (19753898029/40000000000)⟩, ⟨19, false, (3434429851/12500000000)⟩, ⟨18, false, (9407/12500)⟩, ⟨58, false, (34899734467/40000000000)⟩, ⟨49, false, (412990281307/500000000000)⟩, ⟨39, false, (20303684911/25000000000)⟩, ⟨13, false, (4116813631/6250000000)⟩, ⟨34, false, (15776569127/20000000000)⟩, ⟨29, false, (365093/1000000)⟩, ⟨28, false, (1498159451/5000000000)⟩, ⟨12, false, (3434429851/12500000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨158, true, (350216548743/1000000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (14529078687/125000000000)⟩, ⟨145, true, (62181309729/500000000000)⟩, ⟨368, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨128, true, (347/500)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (60296482883/100000000000)⟩, ⟨248, true, (279/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (14258911273/20000000000)⟩, ⟨245, true, (94184959491/500000000000)⟩, ⟨89, true, (347/500)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨17, true, (17851751001/62500000000)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (20575947133/40000000000)⟩, ⟨14, true, (317709/500000)⟩, ⟨45, true, (4223430873/20000000000)⟩, ⟨38, true, (23575205217/200000000000)⟩, ⟨34, true, (381679745133/1000000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmpmm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (216740047651/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 1 8 9 true
              [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12])] ((216740047651/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (5741088727/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((5741088727/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (437818690271/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((437818690271/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (438213/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((438213/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (365093/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((365093/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (162051822553/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((162051822553/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (20303684911/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((20303684911/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (326718904623/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((326718904623/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (219038673991/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((219038673991/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (605647088693/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((605647088693/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (17510832907/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((17510832907/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,6,8) false (19753898029/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 0 6 8 false
              [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10])] ((19753898029/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,9) false (3434429851/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 0 1 9 false
              [(1,[5, 12]), (-1,[0, 12])] ((3434429851/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (9407/12500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((9407/12500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (34899734467/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((34899734467/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (412990281307/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((412990281307/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (20303684911/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((20303684911/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (4116813631/6250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((4116813631/6250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (15776569127/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((15776569127/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (365093/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((365093/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (1498159451/5000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((1498159451/5000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,1) true (3434429851/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 0 2 1 true
              [(1,[1, 5]), (-1,[0, 1])] ((3434429851/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (350216548743/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-350216548743/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (14529078687/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-14529078687/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,1) true (62181309729/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-62181309729/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,6,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,9) true (60296482883/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-60296482883/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (14258911273/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-14258911273/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (94184959491/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-94184959491/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,1,7) false (17851751001/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 0 1 7 true
              [(-1,[5, 8]), (1,[0, 8])] ((-17851751001/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,9) true (20575947133/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 0 4 9 false
              [(-1,[13]), (1,[0]), (1,[3, 12]), (-1,[0, 12])] ((-20575947133/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,4,1) true (317709/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 0 4 1 false
              [(-1,[5]), (1,[0])] ((-317709/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,4,5) true (4223430873/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-4223430873/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,8) true (23575205217/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 0 3 8 false
              [(-1,[2, 11]), (1,[0, 2]), (-1,[0, 10])] ((-23575205217/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (381679745133/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmm.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-381679745133/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,9) 6
def clause : Clause := [[(1,[29]), (-1,[26]), (-1,[269]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,6,8) 7
def clause : Clause := [[(1,[68]), (-1,[67]), (-1,[678]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [[(1,[89]), (-1,[68]), (-1,[689]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,2,3,4,9⟩
def clause : Clause := [[(-1,[23, 49]), (1,[24, 39]), (-1,[29, 34])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,2,3,8,9⟩
def clause : Clause := [[(-1,[23, 89]), (1,[28, 39]), (-1,[29, 38])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨0,2,1,8,9⟩
def clause : Clause := [[(1,[12, 89]), (1,[28, 19]), (-1,[29, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨0,1,6,8,9⟩
def clause : Clause := [[(1,[16, 89]), (-1,[18, 69]), (-1,[19, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨2,4,1,6,9⟩
def clause : Clause := [[(-1,[124, 269]), (1,[246, 129]), (-1,[249, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨2,4,1,7,9⟩
def clause : Clause := [[(1,[124, 279]), (-1,[247, 129]), (-1,[249, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨2,4,1,8,9⟩
def clause : Clause := [[(1,[124, 289]), (-1,[248, 129]), (-1,[249, 128])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨2,1,6,7,9⟩
def clause : Clause := [[(-1,[126, 279]), (-1,[127, 269]), (1,[129, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨2,1,6,8,9⟩
def clause : Clause := [[(-1,[126, 289]), (-1,[128, 269]), (1,[129, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨4,2,5,8,9⟩
def clause : Clause := [[(1,[245, 489]), (-1,[248, 459]), (-1,[249, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(1,[12, 149]), (-1,[14, 129]), (1,[19, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨1,0,3,6,8⟩
def clause : Clause := [[(1,[13, 168]), (-1,[16, 138]), (-1,[18, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨6,0,2,1,9⟩
def clause : Clause := [[(1,[26, 169]), (-1,[16, 269]), (-1,[69, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨6,0,2,8,9⟩
def clause : Clause := [[(1,[26, 689]), (-1,[68, 269]), (-1,[69, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨7,0,1,6,8⟩
def clause : Clause := [[(-1,[17, 678]), (1,[67, 178]), (-1,[78, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨8,0,2,1,7⟩
def clause : Clause := [[(-1,[28, 178]), (1,[18, 278]), (-1,[78, 128])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨8,0,1,6,7⟩
def clause : Clause := [[(-1,[18, 678]), (1,[68, 178]), (-1,[78, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨8,2,4,5,1⟩
def clause : Clause := [[(-1,[248, 158]), (1,[258, 148]), (-1,[128, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨9,0,2,4,6⟩
def clause : Clause := [[(1,[29, 469]), (-1,[49, 269]), (-1,[69, 249])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.plucker ⟨9,0,2,6,8⟩
def clause : Clause := [[(1,[29, 689]), (-1,[69, 289]), (-1,[89, 269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 2 4 0 6 7 8
def clause : Clause := [[(1,[67, 248]), (-1,[678, 24]), (-1,[78, 246]), (-1,[68, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 2 1 0 4 5 6
def clause : Clause := [[(-1,[45, 126]), (-1,[456, 12]), (-1,[56, 124]), (1,[46, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 4 1 0 2 6 9
def clause : Clause := [[(1,[26, 149]), (-1,[269, 14]), (-1,[69, 124]), (1,[29, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 6 9 0 2 1 8
def clause : Clause := [[(1,[12, 689]), (-1,[128, 69]), (-1,[18, 269]), (1,[28, 169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 7 8 0 2 6 9
def clause : Clause := [[(1,[26, 789]), (-1,[269, 78]), (-1,[69, 278]), (-1,[29, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 8 9 0 2 4 7
def clause : Clause := [[(-1,[24, 789]), (-1,[247, 89]), (1,[47, 289]), (-1,[27, 489])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,2,6,9)
def clause : Clause := [[(-1,[26]), (-1,[69]), (1,[29]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (-1,[78]), (1,[48]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,1,6,7)
def clause : Clause := [[(-1,[16]), (-1,[67]), (1,[17]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,1,7,8)
def clause : Clause := [[(-1,[17]), (-1,[78]), (1,[18]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (-1,[78]), (1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (2,4,7,8)
def clause : Clause := [[(-1,[247]), (-1,[278]), (1,[248]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (2,1,6,9)
def clause : Clause := [[(-1,[126]), (-1,[269]), (1,[129]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (2,7,8,9)
def clause : Clause := [[(-1,[278]), (1,[289]), (-1,[279]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.supportPent (8,3,2,0,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C40

namespace C41
def rel : Relation := Relation.fan (0,7,9) 6
def clause : Clause := [[(1,[79]), (-1,[67]), (-1,[679]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (2,4,8) 7
def clause : Clause := [[(1,[248]), (-1,[247]), (-1,[478]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (2,6,8) 7
def clause : Clause := [[(1,[268]), (-1,[267]), (-1,[678]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (3,6,8) 7
def clause : Clause := [[(1,[368]), (-1,[367]), (-1,[678]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.plucker ⟨2,0,4,7,9⟩
def clause : Clause := [[(1,[24, 279]), (-1,[27, 249]), (-1,[29, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.plucker ⟨1,0,6,7,8⟩
def clause : Clause := [[(-1,[16, 178]), (1,[17, 168]), (-1,[18, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.plucker ⟨6,0,1,8,9⟩
def clause : Clause := [[(1,[16, 689]), (-1,[68, 169]), (-1,[69, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.plucker ⟨7,0,2,4,9⟩
def clause : Clause := [[(-1,[27, 479]), (1,[47, 279]), (-1,[79, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨8,0,3,6,7⟩
def clause : Clause := [[(-1,[38, 678]), (1,[68, 378]), (-1,[78, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.six 0 6 4 5 8 9
def clause : Clause := [[(-1,[458, 69]), (1,[589, 46]), (-1,[489, 56]), (-1,[459, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.six 0 7 4 5 8 9
def clause : Clause := [[(-1,[458, 79]), (-1,[589, 47]), (1,[489, 57]), (-1,[459, 78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.six 0 8 2 4 7 9
def clause : Clause := [[(-1,[247, 89]), (-1,[479, 28]), (1,[279, 48]), (-1,[249, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.six 2 4 0 1 7 8
def clause : Clause := [[(1,[17, 248]), (-1,[178, 24]), (-1,[78, 124]), (-1,[18, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.six 6 9 0 2 4 8
def clause : Clause := [[(1,[24, 689]), (-1,[248, 69]), (-1,[48, 269]), (-1,[28, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (0,2,8,9)
def clause : Clause := [[(1,[28]), (1,[89]), (-1,[29]), (-1,[289])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(-1,[14]), (1,[17]), (-1,[47]), (1,[147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (0,4,1,8)
def clause : Clause := [[(-1,[14]), (1,[18]), (-1,[48]), (1,[148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (1,[279]), (-1,[249]), (1,[479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (3,6,7,8)
def clause : Clause := [[(-1,[367]), (-1,[378]), (1,[368]), (-1,[678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.supportPent (8,4,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C61

namespace C62
def rel : Relation := Relation.fan (0,4,8) 7
def clause : Clause := [[(1,[48]), (-1,[47]), (-1,[478]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨0,2,6,8,9⟩
def clause : Clause := [[(1,[26, 89]), (-1,[28, 69]), (-1,[29, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨6,0,2,1,7⟩
def clause : Clause := [[(-1,[26, 167]), (1,[16, 267]), (-1,[67, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨6,0,1,7,8⟩
def clause : Clause := [[(-1,[16, 678]), (1,[67, 168]), (-1,[68, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.six 0 6 2 4 5 1
def clause : Clause := [[(-1,[245, 16]), (-1,[145, 26]), (1,[125, 46]), (-1,[124, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 0 8 2 4 6 9
def clause : Clause := [[(1,[246, 89]), (-1,[469, 28]), (-1,[269, 48]), (-1,[249, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 0 9 1 6 7 8
def clause : Clause := [[(-1,[167, 89]), (-1,[678, 19]), (-1,[178, 69]), (1,[168, 79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(1,[268]), (-1,[289]), (-1,[269]), (1,[689])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.affine (1,6,8,9)
def clause : Clause := [[(-1,[168]), (-1,[189]), (1,[169]), (1,[689])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (0,1,8) 7
def clause : Clause := [[(1,[18]), (-1,[17]), (-1,[178]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨6,0,2,1,8⟩
def clause : Clause := [[(-1,[26, 168]), (1,[16, 268]), (-1,[68, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨6,2,1,8,9⟩
def clause : Clause := [[(-1,[126, 689]), (1,[268, 169]), (-1,[269, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨6,1,7,8,9⟩
def clause : Clause := [[(-1,[167, 689]), (1,[168, 679]), (-1,[169, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (8,3,2,0,6) false (by decide +kernel) (by decide +kernel),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (8,4,5,9,1) true (by decide +kernel) (by decide +kernel),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [19, 49, 37], ⟨26, false, (179093/1000000)⟩⟩, ⟨.polynomial 1, [12, 49, 23], ⟨67, false, (38481/125000)⟩⟩, ⟨.polynomial 2, [12, 52, 51], ⟨689, false, (251771/500000)⟩⟩, ⟨.polynomial 3, [7, 44, 40], ⟨169, false, (179093/1000000)⟩⟩, ⟨.polynomial 4, [66, 59, 64, 63, 20], ⟨24, true, (23753/125000)⟩⟩, ⟨.polynomial 5, [67, 52, 65, 63, 21], ⟨28, true, (23993/200000)⟩⟩, ⟨.polynomial 6, [66, 58, 26, 18, 16], ⟨12, true, (63561/500000)⟩⟩, ⟨.polynomial 7, [59, 56, 58, 57, 17], ⟨16, true, (12919/125000)⟩⟩]
def state0 : List Endpoint := [⟨16, true, (12919/125000)⟩, ⟨12, true, (63561/500000)⟩, ⟨28, true, (23993/200000)⟩, ⟨24, true, (23753/125000)⟩, ⟨169, false, (179093/1000000)⟩, ⟨689, false, (251771/500000)⟩, ⟨67, false, (38481/125000)⟩, ⟨26, false, (179093/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [53, 45, 50, 49, 12], ⟨246, true, (335201/1000000)⟩⟩, ⟨.polynomial 9, [53, 47, 51, 49, 17], ⟨279, true, (11081/50000)⟩⟩, ⟨.polynomial 10, [53, 48, 52, 49, 18], ⟨289, true, (11329/20000)⟩⟩, ⟨.polynomial 11, [52, 1, 51, 48, 15], ⟨267, true, (63761/500000)⟩⟩, ⟨.polynomial 12, [53, 1, 51, 49, 16], ⟨268, true, (321073/1000000)⟩⟩, ⟨.polynomial 13, [56, 39, 55, 40, 22], ⟨489, true, (135429/1000000)⟩⟩, ⟨.polynomial 14, [70, 52, 35, 15, 22], ⟨19, true, (56161/500000)⟩⟩, ⟨.polynomial 15, [7, 47, 67, 49, 32], ⟨168, true, (141761/1000000)⟩⟩]
def state1 : List Endpoint := [⟨168, true, (141761/1000000)⟩, ⟨19, true, (56161/500000)⟩, ⟨489, true, (135429/1000000)⟩, ⟨268, true, (321073/1000000)⟩, ⟨267, true, (63761/500000)⟩, ⟨289, true, (11329/20000)⟩, ⟨279, true, (11081/50000)⟩, ⟨246, true, (335201/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [8, 53, 65, 57, 15], ⟨169, true, (50981/500000)⟩⟩, ⟨.polynomial 17, [67, 54, 66, 4, 14], ⟨26, true, (27707/250000)⟩⟩, ⟨.polynomial 18, [71, 40, 66, 41, 16], ⟨178, true, (57191/500000)⟩⟩, ⟨.polynomial 19, [13, 0, 67, 58, 32], ⟨278, true, (25999/250000)⟩⟩, ⟨.polynomial 20, [72, 42, 68, 4, 31], ⟨178, true, (39347/250000)⟩⟩, ⟨.polynomial 21, [64, 45, 60, 48, 26], ⟨148, true, (200247/1000000)⟩⟩, ⟨.polynomial 22, [77, 59, 71, 64, 41], ⟨469, true, (2277/8000)⟩⟩, ⟨.polynomial 23, [72, 12, 70, 60, 42], ⟨689, true, (321073/1000000)⟩⟩]
def state2 : List Endpoint := [⟨689, true, (321073/1000000)⟩, ⟨469, true, (2277/8000)⟩, ⟨148, true, (200247/1000000)⟩, ⟨178, true, (39347/250000)⟩, ⟨278, true, (25999/250000)⟩, ⟨178, true, (57191/500000)⟩, ⟨26, true, (27707/250000)⟩, ⟨169, true, (50981/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [46, 19, 72, 15, 74, 68, 31], ⟨67, true, (5723/50000)⟩⟩, ⟨.polynomial 25, [82, 66, 53, 18, 79, 70, 31], ⟨46, true, (24803/200000)⟩⟩, ⟨.polynomial 26, [63, 82, 75, 71, 25, 27, 45], ⟨146, true, (6333/31250)⟩⟩, ⟨.polynomial 27, [66, 76, 79, 64, 47, 23, 24], ⟨12, true, (74891/500000)⟩⟩, ⟨.polynomial 28, [65, 76, 77, 8, 88, 50, 27], ⟨789, true, (30897/125000)⟩⟩, ⟨.polynomial 29, [24, 0, 73, 76, 90, 15, 32], ⟨47, true, (35401/250000)⟩⟩, ⟨.polynomial 30, [12, 79, 67], ⟨29, true, (74207/250000)⟩⟩, ⟨.polynomial 31, [1, 79, 56], ⟨48, true, (81901/250000)⟩⟩]
def state3 : List Endpoint := [⟨48, true, (81901/250000)⟩, ⟨29, true, (74207/250000)⟩, ⟨47, true, (35401/250000)⟩, ⟨789, true, (30897/125000)⟩, ⟨12, true, (74891/500000)⟩, ⟨146, true, (6333/31250)⟩, ⟨46, true, (24803/200000)⟩, ⟨67, true, (5723/50000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [24, 7, 55], ⟨17, true, (77703/250000)⟩⟩, ⟨.polynomial 33, [46, 81, 12], ⟨17, false, (125543/250000)⟩⟩, ⟨.polynomial 34, [9, 82, 56], ⟨68, true, (15023/50000)⟩⟩, ⟨.polynomial 35, [84, 45, 11], ⟨68, false, (461469/1000000)⟩⟩, ⟨.polynomial 35, [1, 85, 12], ⟨89, true, (714533/1000000)⟩⟩, ⟨.polynomial 36, [81, 17, 62], ⟨248, true, (72499/250000)⟩⟩, ⟨.polynomial 37, [79, 26, 61], ⟨127, true, (156761/500000)⟩⟩, ⟨.polynomial 38, [80, 76, 22], ⟨129, true, (143981/500000)⟩⟩]
def state4 : List Endpoint := [⟨129, true, (143981/500000)⟩, ⟨127, true, (156761/500000)⟩, ⟨248, true, (72499/250000)⟩, ⟨89, true, (714533/1000000)⟩, ⟨68, false, (461469/1000000)⟩, ⟨68, true, (15023/50000)⟩, ⟨17, false, (125543/250000)⟩, ⟨17, true, (77703/250000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [20, 30, 11], ⟨289, true, (71599/125000)⟩⟩, ⟨.polynomial 40, [71, 5], ⟨38, true, (19143/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 0,4, true⟩, [61, 79, 91, 24, 37, 57], ⟨46, false, (356773/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 0,1, false⟩, [62, 80, 92, 25, 64, 55], ⟨16, false, (204767/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 0,8, true⟩, [63, 81, 93, 26, 38, 54], ⟨68, false, (398931/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 4,5, false⟩, [64, 82, 94, 27, 102, 91, 71], ⟨456, true, (29479/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 4,8, true⟩, [65, 83, 95, 28, 14, 8, 32], ⟨468, true, (111877/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 1,9, true⟩, [66, 84, 96, 29, 32, 7], ⟨169, true, (25491/250000)⟩⟩]
def state5 : List Endpoint := [⟨169, true, (25491/250000)⟩, ⟨468, true, (111877/500000)⟩, ⟨456, true, (29479/200000)⟩, ⟨68, false, (398931/1000000)⟩, ⟨16, false, (204767/1000000)⟩, ⟨46, false, (356773/1000000)⟩, ⟨38, true, (19143/125000)⟩, ⟨289, true, (71599/125000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨169, true, (25491/250000)⟩, ⟨468, true, (111877/500000)⟩, ⟨456, true, (29479/200000)⟩, ⟨68, false, (398931/1000000)⟩, ⟨16, false, (204767/1000000)⟩, ⟨46, false, (356773/1000000)⟩, ⟨38, true, (19143/125000)⟩, ⟨289, true, (71599/125000)⟩, ⟨127, true, (156761/500000)⟩, ⟨89, true, (714533/1000000)⟩, ⟨68, true, (15023/50000)⟩, ⟨17, false, (125543/250000)⟩, ⟨17, true, (77703/250000)⟩, ⟨48, true, (81901/250000)⟩, ⟨29, true, (74207/250000)⟩, ⟨12, true, (74891/500000)⟩, ⟨146, true, (6333/31250)⟩, ⟨46, true, (24803/200000)⟩, ⟨67, true, (5723/50000)⟩, ⟨469, true, (2277/8000)⟩, ⟨148, true, (200247/1000000)⟩, ⟨178, true, (39347/250000)⟩, ⟨26, true, (27707/250000)⟩, ⟨19, true, (56161/500000)⟩, ⟨489, true, (135429/1000000)⟩, ⟨279, true, (11081/50000)⟩, ⟨16, true, (12919/125000)⟩, ⟨28, true, (23993/200000)⟩, ⟨24, true, (23753/125000)⟩, ⟨169, false, (179093/1000000)⟩, ⟨26, false, (179093/1000000)⟩, ⟨189, false, (216740047651/500000000000)⟩, ⟨149, false, (5741088727/20000000000)⟩, ⟨134, false, (437818690271/500000000000)⟩, ⟨289, false, (438213/500000)⟩, ⟨129, false, (365093/1000000)⟩, ⟨125, false, (20303684911/25000000000)⟩, ⟨248, false, (326718904623/500000000000)⟩, ⟨124, false, (219038673991/250000000000)⟩, ⟨245, false, (605647088693/1000000000000)⟩, ⟨89, false, (17510832907/20000000000)⟩, ⟨18, false, (9407/12500)⟩, ⟨58, false, (34899734467/40000000000)⟩, ⟨39, false, (20303684911/25000000000)⟩, ⟨34, false, (15776569127/20000000000)⟩, ⟨29, false, (365093/1000000)⟩, ⟨28, false, (1498159451/5000000000)⟩, ⟨12, false, (3434429851/12500000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (62181309729/500000000000)⟩, ⟨368, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨128, true, (347/500)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (60296482883/100000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (14258911273/20000000000)⟩, ⟨245, true, (94184959491/500000000000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (20575947133/40000000000)⟩, ⟨14, true, (317709/500000)⟩, ⟨45, true, (4223430873/20000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 13, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 27, 30, 33, 34, 38, 40, 42, 43, 44, 47, 48, 49, 50, 51, 52, 54, 55, 56, 57, 58, 61, 62, 64, 66, 67, 68, 69, 70, 71, 74, 75, 77, 78, 79, 81, 83, 84, 85, 87, 89, 90, 92, 93, 94, 96, 97, 100, 102, 103, 104, 105, 110] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 8,9, false⟩, [45, 58, 66, 22, 9, 7], ⟨689, true, (327919/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 1,8, true⟩, [12, 50, 19, 27, 68, 22], ⟨168, true, (160917/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 7, 2,8, false⟩, [43, 23, 67, 14, 29, 61], ⟨278, true, (27713/250000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 0,5, false⟩, [6, 51, 68, 21, 71, 45], ⟨57, false, (444017/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 0,1, false⟩, [7, 52, 69, 22, 8, 45], ⟨17, false, (224709/500000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 2,9, false⟩, [8, 53, 70, 23, 19, 63, 39], ⟨279, false, (188459/500000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 3,8, false⟩, [9, 54, 71, 24, 12, 59], ⟨378, true, (50371/500000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 4,1, false⟩, [10, 55, 72, 25, 77, 23, 27], ⟨147, true, (18891/62500)⟩⟩]
def state6 : List Endpoint := [⟨147, true, (18891/62500)⟩, ⟨378, true, (50371/500000)⟩, ⟨279, false, (188459/500000)⟩, ⟨17, false, (224709/500000)⟩, ⟨57, false, (444017/1000000)⟩, ⟨278, true, (27713/250000)⟩, ⟨168, true, (160917/1000000)⟩, ⟨689, true, (327919/1000000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,8,6), 7, 4,8, true⟩, [11, 56, 73, 26, 21, 9], ⟨478, true, (64267/500000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 4,9, false⟩, [12, 57, 74, 27, 78, 28, 33], ⟨479, true, (64639/250000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 1,8, true⟩, [13, 58, 75, 28, 77, 8], ⟨178, true, (1993/10000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,2, false⟩, [51, 10, 77, 21, 38, 25], ⟨26, true, (22921/200000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [49, 3, 9, 74, 0, 29, 22], ⟨67, true, (142653/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 6,9, true⟩, [50, 4, 10, 75, 71, 32, 12], ⟨679, true, (79471/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,7, false⟩, [49, 14, 72, 74, 22, 39], ⟨267, true, (34079/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [48, 7, 70, 72, 87, 43, 30], ⟨27, true, (21867/200000)⟩⟩]
def state7 : List Endpoint := [⟨27, true, (21867/200000)⟩, ⟨267, true, (34079/250000)⟩, ⟨679, true, (79471/500000)⟩, ⟨67, true, (142653/1000000)⟩, ⟨26, true, (22921/200000)⟩, ⟨178, true, (1993/10000)⟩, ⟨479, true, (64639/250000)⟩, ⟨478, true, (64267/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 0, [4, 82, 74], ⟨29, true, (60121/200000)⟩⟩, ⟨.polynomial 1, [4, 82, 65], ⟨68, true, (328653/1000000)⟩⟩, ⟨.polynomial 41, [5, 84, 4], ⟨79, true, (78919/200000)⟩⟩, ⟨.polynomial 2, [1, 85, 18], ⟨89, true, (187393/250000)⟩⟩, ⟨.polynomial 2, [60, 2, 86], ⟨689, false, (453889/1000000)⟩⟩, ⟨.polynomial 42, [83, 18, 12], ⟨248, true, (166193/500000)⟩⟩, ⟨.polynomial 43, [82, 7, 71], ⟨127, true, (80579/250000)⟩⟩, ⟨.polynomial 3, [83, 81, 23], ⟨129, true, (71991/250000)⟩⟩]
def state8 : List Endpoint := [⟨129, true, (71991/250000)⟩, ⟨127, true, (80579/250000)⟩, ⟨248, true, (166193/500000)⟩, ⟨689, false, (453889/1000000)⟩, ⟨89, true, (187393/250000)⟩, ⟨79, true, (78919/200000)⟩, ⟨68, true, (328653/1000000)⟩, ⟨29, true, (60121/200000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨129, true, (71991/250000)⟩, ⟨127, true, (80579/250000)⟩, ⟨248, true, (166193/500000)⟩, ⟨689, false, (453889/1000000)⟩, ⟨89, true, (187393/250000)⟩, ⟨79, true, (78919/200000)⟩, ⟨68, true, (328653/1000000)⟩, ⟨29, true, (60121/200000)⟩, ⟨27, true, (21867/200000)⟩, ⟨267, true, (34079/250000)⟩, ⟨67, true, (142653/1000000)⟩, ⟨178, true, (1993/10000)⟩, ⟨479, true, (64639/250000)⟩, ⟨378, true, (50371/500000)⟩, ⟨279, false, (188459/500000)⟩, ⟨17, false, (224709/500000)⟩, ⟨57, false, (444017/1000000)⟩, ⟨278, true, (27713/250000)⟩, ⟨456, true, (29479/200000)⟩, ⟨68, false, (398931/1000000)⟩, ⟨46, false, (356773/1000000)⟩, ⟨38, true, (19143/125000)⟩, ⟨12, true, (74891/500000)⟩, ⟨469, true, (2277/8000)⟩, ⟨19, true, (56161/500000)⟩, ⟨169, false, (179093/1000000)⟩, ⟨26, false, (179093/1000000)⟩, ⟨189, false, (216740047651/500000000000)⟩, ⟨149, false, (5741088727/20000000000)⟩, ⟨134, false, (437818690271/500000000000)⟩, ⟨289, false, (438213/500000)⟩, ⟨129, false, (365093/1000000)⟩, ⟨125, false, (20303684911/25000000000)⟩, ⟨248, false, (326718904623/500000000000)⟩, ⟨124, false, (219038673991/250000000000)⟩, ⟨245, false, (605647088693/1000000000000)⟩, ⟨89, false, (17510832907/20000000000)⟩, ⟨18, false, (9407/12500)⟩, ⟨39, false, (20303684911/25000000000)⟩, ⟨34, false, (15776569127/20000000000)⟩, ⟨29, false, (365093/1000000)⟩, ⟨28, false, (1498159451/5000000000)⟩, ⟨12, false, (3434429851/12500000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (62181309729/500000000000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨128, true, (347/500)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (60296482883/100000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (14258911273/20000000000)⟩, ⟨245, true, (94184959491/500000000000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨14, true, (317709/500000)⟩, ⟨45, true, (4223430873/20000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 17, 18, 19, 20, 21, 26, 27, 29, 30, 39, 43, 47, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 44, [9, 17, 43], ⟨268, true, (42521/125000)⟩⟩, ⟨.polynomial 45, [49, 14, 44], ⟨368, true, (143371/500000)⟩⟩, ⟨.polynomial 5, [66, 6, 9, 23, 40], ⟨28, true, (71259/500000)⟩⟩, ⟨.polynomial 7, [63, 62, 27, 9, 39], ⟨16, true, (115879/1000000)⟩⟩, ⟨.polynomial 46, [12, 58, 11, 59, 18], ⟨24, true, (62269/250000)⟩⟩, ⟨.polynomial 9, [60, 5, 59, 6, 39], ⟨279, true, (126191/500000)⟩⟩, ⟨.polynomial 11, [59, 0, 7, 57, 37], ⟨267, true, (18299/125000)⟩⟩, ⟨.polynomial 13, [9, 52, 61, 53, 42], ⟨489, true, (143627/1000000)⟩⟩]
def state9 : List Endpoint := [⟨489, true, (143627/1000000)⟩, ⟨267, true, (18299/125000)⟩, ⟨279, true, (126191/500000)⟩, ⟨24, true, (62269/250000)⟩, ⟨16, true, (115879/1000000)⟩, ⟨28, true, (71259/500000)⟩, ⟨368, true, (143371/500000)⟩, ⟨268, true, (42521/125000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 47, [4, 19, 68, 52, 23], ⟨168, true, (39/200)⟩⟩, ⟨.polynomial 16, [5, 60, 68, 62, 35], ⟨169, true, (108467/1000000)⟩⟩, ⟨.polynomial 17, [16, 61, 69, 9, 13], ⟨26, true, (68519/500000)⟩⟩, ⟨.polynomial 17, [17, 62, 70, 10, 37], ⟨689, true, (347307/1000000)⟩⟩, ⟨.polynomial 48, [18, 2, 71, 3, 15], ⟨16, true, (118493/1000000)⟩⟩, ⟨.polynomial 49, [21, 25, 18, 68, 27], ⟨47, true, (86181/500000)⟩⟩, ⟨.polynomial 19, [11, 25, 72, 66, 51], ⟨278, true, (61753/500000)⟩⟩, ⟨.polynomial 50, [36, 58, 73, 13, 34], ⟨378, true, (102547/1000000)⟩⟩]
def state10 : List Endpoint := [⟨378, true, (102547/1000000)⟩, ⟨278, true, (61753/500000)⟩, ⟨47, true, (86181/500000)⟩, ⟨16, true, (118493/1000000)⟩, ⟨689, true, (347307/1000000)⟩, ⟨26, true, (68519/500000)⟩, ⟨169, true, (108467/1000000)⟩, ⟨168, true, (39/200)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 20, [76, 59, 74, 7, 35], ⟨178, true, (103623/500000)⟩⟩, ⟨.polynomial 51, [63, 76, 9, 78, 62, 23, 37], ⟨589, true, (147351/1000000)⟩⟩, ⟨.polynomial 52, [64, 23, 0, 4, 63, 76, 34], ⟨489, true, (159327/1000000)⟩⟩, ⟨.polynomial 53, [74, 23, 31, 16, 73, 77, 33], ⟨48, true, (86297/200000)⟩⟩, ⟨.polynomial 54, [3, 15, 78, 76, 80, 75, 35], ⟨248, true, (101501/250000)⟩⟩, ⟨.polynomial 25, [84, 74, 39, 43, 82, 77, 53], ⟨46, true, (26601/200000)⟩⟩, ⟨.polynomial 55, [1, 81, 2, 73, 19, 45, 25], ⟨24, true, (32621/125000)⟩⟩, ⟨.polynomial 28, [74, 81, 82, 8, 30, 66, 49], ⟨789, true, (268527/1000000)⟩⟩]
def state11 : List Endpoint := [⟨789, true, (268527/1000000)⟩, ⟨24, true, (32621/125000)⟩, ⟨46, true, (26601/200000)⟩, ⟨248, true, (101501/250000)⟩, ⟨48, true, (86297/200000)⟩, ⟨489, true, (159327/1000000)⟩, ⟨589, true, (147351/1000000)⟩, ⟨178, true, (103623/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 29, [1, 0, 79, 28, 32, 5, 54], ⟨47, true, (179373/1000000)⟩⟩, ⟨.polynomial 30, [14, 65, 76], ⟨69, false, (27011/200000)⟩⟩, ⟨.polynomial 30, [15, 85, 77], ⟨29, true, (161519/500000)⟩⟩, ⟨.polynomial 56, [68, 0, 63], ⟨289, false, (106517/125000)⟩⟩, ⟨.polynomial 57, [90, 3, 43], ⟨147, true, (365373/1000000)⟩⟩, ⟨.polynomial 58, [91, 9, 66], ⟨148, true, (314343/1000000)⟩⟩, ⟨.polynomial 32, [17, 40, 74], ⟨17, true, (177073/500000)⟩⟩, ⟨.polynomial 35, [37, 90, 19], ⟨89, true, (2403/3125)⟩⟩]
def state12 : List Endpoint := [⟨89, true, (2403/3125)⟩, ⟨17, true, (177073/500000)⟩, ⟨148, true, (314343/1000000)⟩, ⟨147, true, (365373/1000000)⟩, ⟨289, false, (106517/125000)⟩, ⟨29, true, (161519/500000)⟩, ⟨69, false, (27011/200000)⟩, ⟨47, true, (179373/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨89, true, (2403/3125)⟩, ⟨17, true, (177073/500000)⟩, ⟨148, true, (314343/1000000)⟩, ⟨147, true, (365373/1000000)⟩, ⟨289, false, (106517/125000)⟩, ⟨29, true, (161519/500000)⟩, ⟨69, false, (27011/200000)⟩, ⟨47, true, (179373/1000000)⟩, ⟨789, true, (268527/1000000)⟩, ⟨24, true, (32621/125000)⟩, ⟨46, true, (26601/200000)⟩, ⟨248, true, (101501/250000)⟩, ⟨48, true, (86297/200000)⟩, ⟨178, true, (103623/500000)⟩, ⟨378, true, (102547/1000000)⟩, ⟨278, true, (61753/500000)⟩, ⟨16, true, (118493/1000000)⟩, ⟨26, true, (68519/500000)⟩, ⟨169, true, (108467/1000000)⟩, ⟨267, true, (18299/125000)⟩, ⟨279, true, (126191/500000)⟩, ⟨28, true, (71259/500000)⟩, ⟨68, true, (328653/1000000)⟩, ⟨67, true, (142653/1000000)⟩, ⟨279, false, (188459/500000)⟩, ⟨17, false, (224709/500000)⟩, ⟨68, false, (398931/1000000)⟩, ⟨469, true, (2277/8000)⟩, ⟨169, false, (179093/1000000)⟩, ⟨26, false, (179093/1000000)⟩, ⟨189, false, (216740047651/500000000000)⟩, ⟨149, false, (5741088727/20000000000)⟩, ⟨134, false, (437818690271/500000000000)⟩, ⟨129, false, (365093/1000000)⟩, ⟨125, false, (20303684911/25000000000)⟩, ⟨248, false, (326718904623/500000000000)⟩, ⟨124, false, (219038673991/250000000000)⟩, ⟨89, false, (17510832907/20000000000)⟩, ⟨18, false, (9407/12500)⟩, ⟨39, false, (20303684911/25000000000)⟩, ⟨34, false, (15776569127/20000000000)⟩, ⟨29, false, (365093/1000000)⟩, ⟨28, false, (1498159451/5000000000)⟩, ⟨12, false, (3434429851/12500000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨145, true, (62181309729/500000000000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨128, true, (347/500)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (60296482883/100000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (14258911273/20000000000)⟩, ⟨245, true, (94184959491/500000000000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨14, true, (317709/500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 19, 21, 22, 25, 26, 29, 38, 42, 46, 47, 51, 55, 57, 58, 59, 60, 61, 63, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 59, [54, 53, 24], ⟨479, true, (159523/500000)⟩⟩, ⟨.polynomial 37, [53, 20, 46], ⟨127, true, (41549/125000)⟩⟩, ⟨.polynomial 38, [54, 52, 20], ⟨129, true, (294467/1000000)⟩⟩, ⟨.polynomial 39, [18, 23, 11], ⟨289, true, (128883/200000)⟩⟩, ⟨.polynomial 60, [51, 18, 48], ⟨368, true, (288547/1000000)⟩⟩, ⟨.polynomial 40, [0, 31], ⟨38, true, (22003/125000)⟩⟩, ⟨.polynomial 61, [8, 36], ⟨489, true, (36229/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 0,8, true⟩, [48, 57, 65, 24, 28, 44], ⟨68, false, (196593/500000)⟩⟩]
def state13 : List Endpoint := [⟨68, false, (196593/500000)⟩, ⟨489, true, (36229/200000)⟩, ⟨38, true, (22003/125000)⟩, ⟨368, true, (288547/1000000)⟩, ⟨289, true, (128883/200000)⟩, ⟨129, true, (294467/1000000)⟩, ⟨127, true, (41549/125000)⟩, ⟨479, true, (159523/500000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 2,8, true⟩, [49, 58, 66, 25, 50, 12], ⟨268, false, (494333/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 4,8, true⟩, [50, 59, 67, 26, 21, 20, 2], ⟨468, true, (18887/62500)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 8,9, false⟩, [51, 60, 68, 27, 10, 6], ⟨689, true, (90007/250000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 1,8, true⟩, [36, 56, 34, 27, 70, 24], ⟨168, true, (99127/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 3,4, true⟩, [50, 0, 34, 28, 52, 44, 60], ⟨346, false, (350127/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 7, 2,8, false⟩, [51, 26, 70, 14, 34, 64], ⟨278, true, (125011/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 0,6, false⟩, [6, 58, 71, 37, 6], ⟨67, false, (103593/500000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 0,9, false⟩, [7, 59, 72, 38, 21, 52], ⟨79, false, (61663/125000)⟩⟩]
def state14 : List Endpoint := [⟨79, false, (61663/125000)⟩, ⟨67, false, (103593/500000)⟩, ⟨278, true, (125011/1000000)⟩, ⟨346, false, (350127/500000)⟩, ⟨168, true, (99127/500000)⟩, ⟨689, true, (90007/250000)⟩, ⟨468, true, (18887/62500)⟩, ⟨268, false, (494333/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,8,6), 7, 2,6, false⟩, [8, 60, 73, 39, 33, 7], ⟨267, false, (28509/125000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 2,9, false⟩, [9, 61, 74, 40, 22, 67, 21], ⟨279, false, (350621/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 3,8, false⟩, [10, 62, 75, 41, 12, 13], ⟨378, true, (27471/250000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 4,8, true⟩, [11, 63, 76, 42, 31, 9], ⟨478, true, (5423/31250)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 1,8, true⟩, [12, 64, 77, 43, 79, 8], ⟨178, true, (52761/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [56, 1, 7, 75, 38, 31, 43], ⟨67, true, (161921/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,7, false⟩, [55, 40, 72, 74, 20, 42], ⟨267, true, (148959/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,7, true⟩, [56, 41, 73, 75, 77, 26, 22], ⟨467, true, (109981/500000)⟩⟩]
def state15 : List Endpoint := [⟨467, true, (109981/500000)⟩, ⟨267, true, (148959/1000000)⟩, ⟨67, true, (161921/1000000)⟩, ⟨178, true, (52761/250000)⟩, ⟨478, true, (5423/31250)⟩, ⟨378, true, (27471/250000)⟩, ⟨279, false, (350621/1000000)⟩, ⟨267, false, (28509/125000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def kept16 : List Endpoint := [⟨467, true, (109981/500000)⟩, ⟨267, true, (148959/1000000)⟩, ⟨67, true, (161921/1000000)⟩, ⟨178, true, (52761/250000)⟩, ⟨478, true, (5423/31250)⟩, ⟨378, true, (27471/250000)⟩, ⟨279, false, (350621/1000000)⟩, ⟨267, false, (28509/125000)⟩, ⟨79, false, (61663/125000)⟩, ⟨67, false, (103593/500000)⟩, ⟨278, true, (125011/1000000)⟩, ⟨346, false, (350127/500000)⟩, ⟨689, true, (90007/250000)⟩, ⟨68, false, (196593/500000)⟩, ⟨38, true, (22003/125000)⟩, ⟨129, true, (294467/1000000)⟩, ⟨479, true, (159523/500000)⟩, ⟨29, true, (161519/500000)⟩, ⟨47, true, (179373/1000000)⟩, ⟨24, true, (32621/125000)⟩, ⟨26, true, (68519/500000)⟩, ⟨469, true, (2277/8000)⟩, ⟨169, false, (179093/1000000)⟩, ⟨26, false, (179093/1000000)⟩, ⟨149, false, (5741088727/20000000000)⟩, ⟨125, false, (20303684911/25000000000)⟩, ⟨248, false, (326718904623/500000000000)⟩, ⟨124, false, (219038673991/250000000000)⟩, ⟨89, false, (17510832907/20000000000)⟩, ⟨18, false, (9407/12500)⟩, ⟨39, false, (20303684911/25000000000)⟩, ⟨29, false, (365093/1000000)⟩, ⟨28, false, (1498159451/5000000000)⟩, ⟨12, false, (3434429851/12500000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨145, true, (62181309729/500000000000)⟩, ⟨367, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨128, true, (347/500)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (60296482883/100000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (14258911273/20000000000)⟩, ⟨245, true, (94184959491/500000000000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨14, true, (317709/500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked16 : references state15 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 16, 18, 21, 23, 29, 31, 33, 41, 51, 52, 53, 55, 58, 59, 60, 61, 62, 63, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86] = some kept16 := by decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(3,4,6), 7, 0,2, false⟩, [11, 0, 37, 38, 51, 19, 20], ⟨27, true, (30289/250000)⟩⟩, ⟨.polynomial 62, [19, 47, 5], ⟨48, true, (445909/1000000)⟩⟩, ⟨.polynomial 1, [4, 48, 36], ⟨68, true, (347921/1000000)⟩⟩, ⟨.polynomial 2, [0, 50, 15], ⟨89, true, (800949/1000000)⟩⟩, ⟨.polynomial 2, [32, 1, 51], ⟨689, false, (434621/1000000)⟩⟩, ⟨.polynomial 43, [46, 6, 40], ⟨127, true, (334959/1000000)⟩⟩, ⟨.polynomial 44, [7, 16, 40], ⟨268, true, (36697/100000)⟩⟩, ⟨.polynomial 45, [44, 12, 41], ⟨368, true, (73971/250000)⟩⟩]
def state16 : List Endpoint := [⟨368, true, (73971/250000)⟩, ⟨268, true, (36697/100000)⟩, ⟨127, true, (334959/1000000)⟩, ⟨689, false, (434621/1000000)⟩, ⟨89, true, (800949/1000000)⟩, ⟨68, true, (347921/1000000)⟩, ⟨48, true, (445909/1000000)⟩, ⟨27, true, (30289/250000)⟩] ++ kept16
theorem checked16 : replayWithCorners facts clauses kept16 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 5, [59, 4, 25, 22, 38], ⟨28, true, (40433/250000)⟩⟩, ⟨.polynomial 63, [0, 56, 26, 6, 37], ⟨26, true, (145547/1000000)⟩⟩, ⟨.polynomial 46, [9, 52, 27, 53, 16], ⟨24, true, (73509/250000)⟩⟩, ⟨.polynomial 9, [54, 26, 53, 5, 38], ⟨279, true, (261773/1000000)⟩⟩, ⟨.polynomial 14, [62, 27, 45, 36, 39], ⟨19, true, (6177/50000)⟩⟩, ⟨.polynomial 64, [3, 48, 15, 54, 20], ⟨16, true, (62687/500000)⟩⟩, ⟨.polynomial 16, [0, 53, 61, 55, 37], ⟨169, true, (113397/1000000)⟩⟩, ⟨.polynomial 17, [12, 54, 62, 8, 10], ⟨26, true, (38243/250000)⟩⟩]
def state17 : List Endpoint := [⟨26, true, (38243/250000)⟩, ⟨169, true, (113397/1000000)⟩, ⟨16, true, (62687/500000)⟩, ⟨19, true, (6177/50000)⟩, ⟨279, true, (261773/1000000)⟩, ⟨24, true, (73509/250000)⟩, ⟨26, true, (145547/1000000)⟩, ⟨28, true, (40433/250000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 17, [13, 55, 63, 9, 39], ⟨689, true, (37123/100000)⟩⟩, ⟨.polynomial 17, [40, 12, 14, 56, 64], ⟨268, false, (489043/1000000)⟩⟩, ⟨.polynomial 65, [4, 52, 15, 53, 27], ⟨168, true, (6639/31250)⟩⟩, ⟨.polynomial 48, [16, 4, 66, 0, 14], ⟨16, true, (27247/200000)⟩⟩, ⟨.polynomial 19, [11, 23, 66, 60, 49], ⟨278, true, (65559/500000)⟩⟩, ⟨.polynomial 50, [35, 55, 67, 13, 34], ⟨378, true, (5581/50000)⟩⟩, ⟨.polynomial 20, [70, 56, 68, 3, 35], ⟨178, true, (214401/1000000)⟩⟩, ⟨.polynomial 66, [68, 3, 59, 7, 67, 72, 48], ⟨46, true, (136663/1000000)⟩⟩]
def state18 : List Endpoint := [⟨46, true, (136663/1000000)⟩, ⟨178, true, (214401/1000000)⟩, ⟨378, true, (5581/50000)⟩, ⟨278, true, (65559/500000)⟩, ⟨16, true, (27247/200000)⟩, ⟨168, true, (6639/31250)⟩, ⟨268, false, (489043/1000000)⟩, ⟨689, true, (37123/100000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨46, true, (136663/1000000)⟩, ⟨178, true, (214401/1000000)⟩, ⟨378, true, (5581/50000)⟩, ⟨278, true, (65559/500000)⟩, ⟨16, true, (27247/200000)⟩, ⟨268, false, (489043/1000000)⟩, ⟨689, true, (37123/100000)⟩, ⟨26, true, (38243/250000)⟩, ⟨19, true, (6177/50000)⟩, ⟨279, true, (261773/1000000)⟩, ⟨24, true, (73509/250000)⟩, ⟨28, true, (40433/250000)⟩, ⟨689, false, (434621/1000000)⟩, ⟨89, true, (800949/1000000)⟩, ⟨68, true, (347921/1000000)⟩, ⟨48, true, (445909/1000000)⟩, ⟨67, true, (161921/1000000)⟩, ⟨279, false, (350621/1000000)⟩, ⟨79, false, (61663/125000)⟩, ⟨67, false, (103593/500000)⟩, ⟨68, false, (196593/500000)⟩, ⟨479, true, (159523/500000)⟩, ⟨29, true, (161519/500000)⟩, ⟨469, true, (2277/8000)⟩, ⟨169, false, (179093/1000000)⟩, ⟨26, false, (179093/1000000)⟩, ⟨248, false, (326718904623/500000000000)⟩, ⟨89, false, (17510832907/20000000000)⟩, ⟨18, false, (9407/12500)⟩, ⟨39, false, (20303684911/25000000000)⟩, ⟨29, false, (365093/1000000)⟩, ⟨28, false, (1498159451/5000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨128, true, (347/500)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (60296482883/100000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨14, true, (317709/500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 6, 7, 8, 11, 12, 13, 15, 19, 20, 21, 22, 26, 30, 32, 33, 37, 40, 41, 45, 46, 47, 50, 52, 53, 54, 55, 56, 58, 59, 61, 63, 64, 65, 66, 67, 70, 71, 74, 75] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 67, [23, 11, 35, 15, 38, 14, 27], ⟨246, true, (67909/200000)⟩⟩, ⟨.polynomial 53, [40, 14, 22, 12, 39, 41, 18], ⟨48, true, (259773/500000)⟩⟩, ⟨.polynomial 68, [35, 15, 34, 10, 3, 43, 20], ⟨168, true, (53677/250000)⟩⟩, ⟨.polynomial 24, [35, 13, 43, 2, 17, 42, 22], ⟨248, true, (55071/125000)⟩⟩, ⟨.polynomial 28, [39, 44, 45, 7, 26, 36, 29], ⟨789, true, (8879/31250)⟩⟩, ⟨.polynomial 30, [12, 46, 40], ⟨29, true, (84743/250000)⟩⟩, ⟨.polynomial 58, [48, 4, 34], ⟨148, true, (100601/250000)⟩⟩, ⟨.polynomial 32, [11, 23, 40], ⟨17, true, (97789/250000)⟩⟩]
def state19 : List Endpoint := [⟨17, true, (97789/250000)⟩, ⟨148, true, (100601/250000)⟩, ⟨29, true, (84743/250000)⟩, ⟨789, true, (8879/31250)⟩, ⟨248, true, (55071/125000)⟩, ⟨168, true, (53677/250000)⟩, ⟨48, true, (259773/500000)⟩, ⟨246, true, (67909/200000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 69, [36, 22, 5], ⟨16, false, (189931/1000000)⟩⟩, ⟨.polynomial 69, [13, 23, 6], ⟨18, true, (43679/62500)⟩⟩, ⟨.polynomial 35, [24, 51, 16], ⟨89, true, (812151/1000000)⟩⟩, ⟨.polynomial 70, [16, 46, 23], ⟨289, false, (103833/125000)⟩⟩, ⟨.polynomial 39, [15, 21, 7], ⟨289, true, (677019/1000000)⟩⟩, ⟨.polynomial 60, [47, 15, 45], ⟨368, true, (14881/50000)⟩⟩, ⟨.polynomial 71, [11, 38, 26], ⟨189, false, (199503/500000)⟩⟩, ⟨.polynomial 40, [1, 35], ⟨38, true, (18323/100000)⟩⟩]
def state20 : List Endpoint := [⟨38, true, (18323/100000)⟩, ⟨189, false, (199503/500000)⟩, ⟨368, true, (14881/50000)⟩, ⟨289, true, (677019/1000000)⟩, ⟨289, false, (103833/125000)⟩, ⟨89, true, (812151/1000000)⟩, ⟨18, true, (43679/62500)⟩, ⟨16, false, (189931/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 61, [9, 1], ⟨489, true, (61363/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 0,8, true⟩, [47, 52, 58, 24, 28, 44], ⟨68, false, (388291/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 2,8, true⟩, [48, 53, 59, 25, 49, 6], ⟨268, false, (2419/5000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 4,8, true⟩, [49, 54, 60, 26, 17, 15, 2], ⟨468, true, (364973/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 8,9, false⟩, [50, 55, 61, 27, 9, 7], ⟨689, true, (75867/200000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 7, 2,8, false⟩, [49, 22, 61, 13, 32, 57], ⟨278, true, (131839/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 0,1, false⟩, [4, 54, 62, 38, 13, 50], ⟨17, false, (218779/500000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 0,6, false⟩, [5, 55, 63, 39, 5], ⟨67, false, (202291/1000000)⟩⟩]
def state21 : List Endpoint := [⟨67, false, (202291/1000000)⟩, ⟨17, false, (218779/500000)⟩, ⟨278, true, (131839/1000000)⟩, ⟨689, true, (75867/200000)⟩, ⟨468, true, (364973/1000000)⟩, ⟨268, false, (2419/5000)⟩, ⟨68, false, (388291/1000000)⟩, ⟨489, true, (61363/250000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨67, false, (202291/1000000)⟩, ⟨17, false, (218779/500000)⟩, ⟨278, true, (131839/1000000)⟩, ⟨689, true, (75867/200000)⟩, ⟨468, true, (364973/1000000)⟩, ⟨268, false, (2419/5000)⟩, ⟨68, false, (388291/1000000)⟩, ⟨38, true, (18323/100000)⟩, ⟨18, true, (43679/62500)⟩, ⟨29, true, (84743/250000)⟩, ⟨168, true, (53677/250000)⟩, ⟨48, true, (259773/500000)⟩, ⟨46, true, (136663/1000000)⟩, ⟨16, true, (27247/200000)⟩, ⟨26, true, (38243/250000)⟩, ⟨689, false, (434621/1000000)⟩, ⟨68, true, (347921/1000000)⟩, ⟨67, true, (161921/1000000)⟩, ⟨26, false, (179093/1000000)⟩, ⟨248, false, (326718904623/500000000000)⟩, ⟨89, false, (17510832907/20000000000)⟩, ⟨18, false, (9407/12500)⟩, ⟨39, false, (20303684911/25000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 8, 14, 18, 21, 22, 24, 28, 31, 36, 38, 40, 49, 50, 51, 52, 53, 56, 57, 59, 61, 63, 64, 65, 67] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,8,6), 7, 2,6, false⟩, [6, 23, 28, 17, 14, 5], ⟨267, false, (215411/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 4,8, true⟩, [7, 24, 29, 18, 12, 5], ⟨478, true, (52963/250000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 1,8, true⟩, [8, 25, 30, 19, 10, 12], ⟨178, true, (21881/100000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 6,9, false⟩, [9, 26, 31, 20, 32, 18], ⟨679, false, (102077/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [23, 2, 6, 31, 18, 16, 20], ⟨67, true, (172017/1000000)⟩⟩, ⟨.polynomial 72, [18, 0, 29], ⟨17, true, (100313/250000)⟩⟩, ⟨.polynomial 72, [7, 1, 30], ⟨16, false, (172541/1000000)⟩⟩, ⟨.polynomial 73, [1, 35, 4], ⟨18, true, (356531/500000)⟩⟩]
def state22 : List Endpoint := [⟨18, true, (356531/500000)⟩, ⟨16, false, (172541/1000000)⟩, ⟨17, true, (100313/250000)⟩, ⟨67, true, (172017/1000000)⟩, ⟨679, false, (102077/500000)⟩, ⟨178, true, (21881/100000)⟩, ⟨478, true, (52963/250000)⟩, ⟨267, false, (215411/1000000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 73, [29, 2, 36], ⟨178, false, (64577/250000)⟩⟩, ⟨.polynomial 1, [4, 37, 32], ⟨68, true, (358017/1000000)⟩⟩, ⟨.polynomial 2, [0, 39, 13], ⟨89, true, (51897/62500)⟩⟩, ⟨.polynomial 2, [31, 1, 40], ⟨689, false, (16981/40000)⟩⟩, ⟨.polynomial 5, [42, 1, 21, 19, 34], ⟨28, true, (4289/25000)⟩⟩, ⟨.polynomial 63, [0, 42, 22, 3, 33], ⟨26, true, (156831/1000000)⟩⟩, ⟨.polynomial 47, [27, 11, 6, 38, 15], ⟨168, true, (219683/1000000)⟩⟩, ⟨.polynomial 64, [1, 39, 10, 41, 14], ⟨16, true, (70987/500000)⟩⟩]
def state23 : List Endpoint := [⟨16, true, (70987/500000)⟩, ⟨168, true, (219683/1000000)⟩, ⟨26, true, (156831/1000000)⟩, ⟨28, true, (4289/25000)⟩, ⟨689, false, (16981/40000)⟩, ⟨89, true, (51897/62500)⟩, ⟨68, true, (358017/1000000)⟩, ⟨178, false, (64577/250000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 74, [2, 1, 6, 42, 9], ⟨268, true, (98163/250000)⟩⟩, ⟨.polynomial 16, [1, 42, 46, 43, 35], ⟨169, true, (61009/500000)⟩⟩, ⟨.polynomial 17, [8, 43, 47, 1, 36], ⟨689, true, (389809/1000000)⟩⟩, ⟨.polynomial 17, [37, 7, 9, 44, 48], ⟨268, false, (91901/200000)⟩⟩, ⟨.polynomial 65, [4, 43, 10, 44, 20], ⟨168, true, (114931/500000)⟩⟩, ⟨.polynomial 48, [11, 3, 50, 0, 9], ⟨16, true, (153257/1000000)⟩⟩, ⟨.polynomial 75, [48, 3, 47, 1, 2], ⟨169, true, (15677/125000)⟩⟩, ⟨.polynomial 76, [47, 4, 0, 46, 19], ⟨168, true, (14669/62500)⟩⟩]
def state24 : List Endpoint := [⟨168, true, (14669/62500)⟩, ⟨169, true, (15677/125000)⟩, ⟨16, true, (153257/1000000)⟩, ⟨168, true, (114931/500000)⟩, ⟨268, false, (91901/200000)⟩, ⟨689, true, (389809/1000000)⟩, ⟨169, true, (61009/500000)⟩, ⟨268, true, (98163/250000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨168, true, (14669/62500)⟩, ⟨16, true, (153257/1000000)⟩, ⟨178, false, (64577/250000)⟩, ⟨17, true, (100313/250000)⟩, ⟨67, false, (202291/1000000)⟩, ⟨18, false, (9407/12500)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 2, 15, 18, 24, 45, 47, 48, 52] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.polynomial 18, [3, 6, 8, 7, 2], ⟨67, true, (44487/250000)⟩⟩, ⟨.polynomial 18, [4, 7, 9, 8, 5], ⟨178, true, (28403/125000)⟩⟩, ⟨.polynomial 69, [3, 7, 2], ⟨68, false, (364599/1000000)⟩⟩, ⟨.polynomial 33, [8, 11, 1], ⟨17, false, (27021/62500)⟩⟩, ⟨.polynomial 34, [3, 1, 10], ⟨78, false, (93651/1000000)⟩⟩, ⟨.polynomial 34, [4, 13, 11], ⟨68, true, (90987/250000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 0,8, true⟩, [2, 13, 5, 7, 11, 1], ⟨68, false, (357103/1000000)⟩⟩]
def state25 : List Endpoint := [⟨68, false, (357103/1000000)⟩, ⟨68, true, (90987/250000)⟩, ⟨78, false, (93651/1000000)⟩, ⟨17, false, (27021/62500)⟩, ⟨68, false, (364599/1000000)⟩, ⟨178, true, (28403/125000)⟩, ⟨67, true, (44487/250000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 2)
    (hbox : BoundsRpmpmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hAQR : OrientHolds false (Bracket.eval W (0,7,8)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9))) : False := by
  have hs := signs_hold p hc hbox hAFP hAEQ hAPS hAQR hBEQ hBPS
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
  have hkept16 := retain_endpoints hstate15 retainChecked16
  have hstate16 := replayWithCorners_sound hs hx hr hkept16 checked16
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
  have hkept25 := retain_endpoints hstate24 retainChecked25
  have hstate25 := replayWithCorners_sound hs hx hr hkept25 checked25
  exact false_of_endpoints (index := areaIndex (0,6,8))
    (l := 1) (u := 0) (low := (90987/250000)) (high := (357103/1000000))
    hstate25 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 2)
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hAQR : OrientHolds false (Bracket.eval W (0,7,8)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9))) : False := by
  have hbox := BoundsRpmpmm.bounds_hold p hc  hAFP hAEQ hAPS hAQR hBEQ
  exact Stage0.excluded p hc hbox hAFP hAEQ hAPS hAQR hBEQ hBPS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.CR_HA.Rpmpmmm
