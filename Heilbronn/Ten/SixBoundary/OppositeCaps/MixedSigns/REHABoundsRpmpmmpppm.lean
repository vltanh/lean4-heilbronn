module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.REHA
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.REHABoundsRpmpmmppp

/-! The scalar contradiction of the HA/RE route BoundsRpmpmmpppm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.BoundsRpmpmmpppm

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

open MixedSigns.RE_HA (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (5,7,2) false, Bracket.fact (6,8,9) true, Bracket.fact (1,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,5,6) true, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) true, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) true, Bracket.fact (0,4,7) false, Bracket.fact (0,6,9) true, Bracket.fact (2,4,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : BoundsRpmpmmppp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) true :: Bracket.fact (0,4,7) false :: Bracket.fact (0,6,9) true :: Bracket.fact (2,4,7) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) true :: Bracket.fact (1,7,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) true hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) false hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,9) true hAPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) false hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmppp.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-158498834667/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,4,6) true) := by
    apply Bracket.fact_intro (0,4,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmppp.Stage1.terminalBox 0 4 6 false
            [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6])] ((183510925491/10040000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,4,6) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,5,7) false) := by
    apply Bracket.fact_intro (0,5,7) false
    have hl := p.domain.abs_clearance (a := 0) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmppp.Stage1.terminalBox 0 5 7 true
            [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8])] ((-130059633/1575025000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,5,7) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmppp.Stage1.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-26918450829/125000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmppp.Stage1.terminalBox 2 4 6 false
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((-8467503/39375625))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmppp.Stage1.terminalBox 2 5 6 false
            [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1])] ((-934646395311/25100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,5,6) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmppp.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-217867277091/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,1,7) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmppp.Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-1999599148437/10040000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,6,8) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmppp.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((20465039774697/251000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,7,8) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmppp.Stage1.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((-16357905063/125000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmppp.Stage1.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-332739/1000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmppp.Stage1.terminalBox 3 6 9 true
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((184485781377/50200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb12 := (Bracket.fact (3,6,9) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmppp.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-2575304582477/12550000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb13 := (Bracket.fact (4,6,9) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmppp.Stage1.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-9036623199/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb14 := (Bracket.fact (4,7,9) false) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmppp.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-258219489303/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (5,6,8) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmppp.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((1053309369859/25100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb16 := (Bracket.fact (5,7,8) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    apply Bracket.fact_intro (1,6,8) true
    have hl := p.domain.abs_clearance (a := 1) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmppp.Stage1.terminalBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((13082226649547/251000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb17 := (Bracket.fact (1,6,8) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmppp.Stage1.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-894967637396661/12600200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb18 := (Bracket.fact (6,8,9) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  let tb19 := (Bracket.fact (5,7,2) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨1, .hull 4, .central true, .hull 3, false, false⟩]) ht18 (by rfl)
  exact ht19

def seeds : List Endpoint := [⟨568, false, (8150874617/12600200000)⟩, ⟨158, false, (50474640249/63001000000)⟩, ⟨156, false, (1051548539/2520040000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25534387033/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨127, false, (8150874617/12600200000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (51361471943/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨36, false, (1051548539/2520040000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (1424431407/12500000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (257795988543/1000000000000)⟩, ⟨156, true, (175651326449/1000000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨469, true, (2575304582477/12550000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (332739/1000000)⟩, ⟨135, true, (328507/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨346, true, (339161034723/1000000000000)⟩, ⟨134, true, (145812841/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (5437679/50200000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (551923897093/1000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (8467503/39375625)⟩, ⟨124, true, (166793750957/250000000000)⟩, ⟨245, true, (11639528057/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (24662218653/200000000000)⟩, ⟨235, true, (279/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (10105197671/100000000000)⟩, ⟨59, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (233371/500000)⟩, ⟨45, true, (12526359751/63001000000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (175651326449/1000000000000)⟩, ⟨35, true, (328507/500000)⟩, ⟨34, true, (51445629162879/125500000000000)⟩, ⟨29, true, (5437679/50200000)⟩, ⟨28, true, (3144361/31375000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (11173057107/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmpmmppp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,6,8) true (8150874617/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmppp.Stage1.terminalBox 5 6 8 true
              [(1,[6, 11]), (-1,[6]), (-1,[4, 11]), (-1,[7, 10]), (1,[4, 7]), (1,[10])] ((8150874617/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (50474640249/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmppp.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((50474640249/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,6) true (1051548539/2520040000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmppp.Stage1.terminalBox 5 1 6 true
              [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6])] ((1051548539/2520040000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmppp.Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmppp.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmppp.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (25534387033/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmppp.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((25534387033/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmppp.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,7) false (8150874617/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmppp.Stage1.terminalBox 2 1 7 false
              [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5])] ((8150874617/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmppp.Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (51361471943/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmppp.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((51361471943/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmppp.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmppp.Stage1.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmppp.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmppp.Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmppp.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmppp.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmppp.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmppp.Stage1.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmppp.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmppp.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,6) true (1051548539/2520040000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmppp.Stage1.terminalBox 0 3 6 true
              [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6])] ((1051548539/2520040000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmppp.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmppp.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,7,9) false (1424431407/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmppp.Stage1.terminalBox 5 7 9 true
              [(1,[8, 13]), (-1,[8]), (-1,[4, 13]), (-1,[9, 12]), (1,[4, 9]), (1,[12])] ((-1424431407/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,7) true (257795988543/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmppp.Stage1.terminalBox 5 1 7 false
              [(1,[4, 9]), (1,[5, 8]), (-1,[4, 5]), (-1,[8])] ((-257795988543/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (5,1,6) true (175651326449/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmppp.Stage1.terminalBox 5 1 6 false
              [(1,[4, 7]), (1,[5, 6]), (-1,[4, 5]), (-1,[6])] ((-175651326449/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,6,9) false (2575304582477/12550000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmppp.Stage1.terminalBox 4 6 9 true
              [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-2575304582477/12550000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmppp.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,6) true (332739/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmppp.Stage1.terminalBox 3 5 6 false
              [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-332739/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,5,1) true (328507/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmppp.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-328507/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,6) true (339161034723/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmppp.Stage1.terminalBox 3 4 6 false
              [(-1,[7]), (1,[2, 7]), (1,[3, 6]), (-1,[2, 3])] ((-339161034723/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (145812841/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmppp.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-145812841/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmppp.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,9) false (5437679/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmppp.Stage1.terminalBox 2 1 9 true
              [(-1,[1, 13]), (-1,[5, 12]), (1,[1, 5])] ((-5437679/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,9) true (551923897093/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmppp.Stage1.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-551923897093/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,6) true (8467503/39375625) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmppp.Stage1.terminalBox 2 4 6 false
              [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((-8467503/39375625))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,1) true (166793750957/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmppp.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-166793750957/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (11639528057/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmppp.Stage1.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-11639528057/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,3,6) true (24662218653/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmppp.Stage1.terminalBox 2 3 6 false
              [(-1,[2, 7]), (1,[1, 7])] ((-24662218653/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,1,6) false (10105197671/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmppp.Stage1.terminalBox 0 1 6 true
              [(-1,[5, 6]), (1,[0, 6])] ((-10105197671/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,1) true (233371/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmppp.Stage1.terminalBox 0 4 1 false
              [(-1,[5]), (1,[0])] ((-233371/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,4,5) true (12526359751/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmppp.Stage1.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-12526359751/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,6) true (175651326449/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmppp.Stage1.terminalBox 0 3 6 false
              [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-175651326449/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (328507/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmppp.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-328507/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (51445629162879/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmppp.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-51445629162879/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,9) true (5437679/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmppp.Stage1.terminalBox 0 2 9 false
              [(-1,[1, 13]), (1,[0, 1]), (-1,[0, 12])] ((-5437679/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,8) true (3144361/31375000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmppp.Stage1.terminalBox 0 2 8 false
              [(-1,[1, 11]), (1,[0, 1]), (-1,[0, 10])] ((-3144361/31375000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (5966112967/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmppp.Stage1.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-5966112967/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,4) true (11173057107/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmppp.Stage1.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-11173057107/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (0,5,1) 6
def clause : Clause := [[(1,[15]), (-1,[56]), (-1,[156]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨0,4,5,1,6⟩
def clause : Clause := [[(-1,[45, 16]), (-1,[14, 56]), (1,[46, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨2,4,1,6,9⟩
def clause : Clause := [[(-1,[124, 269]), (-1,[246, 129]), (1,[249, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,3,5,6,9⟩
def clause : Clause := [[(-1,[135, 169]), (-1,[136, 159]), (1,[139, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 0 4 3 1 6 9
def clause : Clause := [[(-1,[136, 49]), (-1,[169, 34]), (1,[369, 14]), (-1,[139, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 0 5 2 3 6 9
def clause : Clause := [[(1,[236, 59]), (-1,[369, 25]), (-1,[269, 35]), (-1,[239, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 0 5 3 1 6 9
def clause : Clause := [[(-1,[136, 59]), (-1,[169, 35]), (1,[369, 15]), (-1,[139, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 2 3 5 1 7 8
def clause : Clause := [[(-1,[157, 238]), (-1,[178, 235]), (-1,[578, 123]), (1,[158, 237])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 2 4 3 5 7 9
def clause : Clause := [[(-1,[357, 249]), (1,[579, 234]), (-1,[379, 245]), (-1,[359, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 2 4 3 1 7 8
def clause : Clause := [[(1,[137, 248]), (-1,[178, 234]), (-1,[378, 124]), (-1,[138, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 2 9 0 3 5 6
def clause : Clause := [[(-1,[35, 269]), (-1,[356, 29]), (-1,[56, 239]), (1,[36, 259])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 9 3 4 1 6
def clause : Clause := [[(-1,[134, 269]), (1,[146, 239]), (-1,[136, 249]), (-1,[346, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 5 2 4 1 7
def clause : Clause := [[(-1,[124, 357]), (1,[147, 235]), (-1,[127, 345]), (-1,[247, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 5 2 4 7 9
def clause : Clause := [[(-1,[247, 359]), (1,[479, 235]), (-1,[279, 345]), (-1,[249, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 1 0 2 5 6
def clause : Clause := [[(-1,[25, 136]), (1,[256, 13]), (-1,[56, 123]), (-1,[26, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 1 2 4 5 7
def clause : Clause := [[(-1,[245, 137]), (-1,[457, 123]), (1,[257, 134]), (-1,[247, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 1 2 4 6 9
def clause : Clause := [[(-1,[246, 139]), (1,[469, 123]), (-1,[269, 134]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (1,[569, 123]), (-1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 7 8 0 3 5 1
def clause : Clause := [[(-1,[35, 178]), (1,[135, 78]), (-1,[15, 378]), (-1,[13, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,5,6,9)
def clause : Clause := [[(-1,[56]), (-1,[69]), (1,[59]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (2,3,4,7)
def clause : Clause := [[(1,[234]), (-1,[247]), (-1,[237]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.supportPent (2,3,8,7,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C34

namespace C35
def rel : Relation := Relation.fan (2,3,4) 7
def clause : Clause := [[(1,[234]), (-1,[237]), (-1,[347]), (-1,[247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (2,7,9) 6
def clause : Clause := [[(1,[279]), (-1,[267]), (-1,[679]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (3,5,6) 7
def clause : Clause := [[(1,[356]), (-1,[357]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.plucker ⟨0,3,5,1,6⟩
def clause : Clause := [[(-1,[35, 16]), (-1,[13, 56]), (1,[36, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 2 9 3 5 1 6
def clause : Clause := [[(-1,[135, 269]), (1,[156, 239]), (-1,[136, 259]), (-1,[356, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 3 1 0 2 6 9
def clause : Clause := [[(-1,[26, 139]), (-1,[269, 13]), (1,[69, 123]), (-1,[29, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 7 8 2 3 4 1
def clause : Clause := [[(-1,[234, 178]), (1,[134, 278]), (-1,[124, 378]), (-1,[123, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (0,5,1,6)
def clause : Clause := [[(1,[15]), (-1,[16]), (-1,[56]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C45

namespace C46
def rel : Relation := Relation.fan (2,4,8) 7
def clause : Clause := [[(1,[248]), (-1,[247]), (-1,[478]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (3,4,6) 7
def clause : Clause := [[(1,[346]), (-1,[347]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.six 2 4 3 5 7 8
def clause : Clause := [[(-1,[357, 248]), (1,[578, 234]), (-1,[378, 245]), (-1,[358, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.six 0 5 2 1 6 9
def clause : Clause := [[(1,[126, 59]), (-1,[169, 25]), (-1,[269, 15]), (-1,[129, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (4,6,8) 7
def clause : Clause := [[(1,[468]), (-1,[467]), (-1,[678]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (2,4,7,8)
def clause : Clause := [[(-1,[247]), (-1,[278]), (1,[248]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,8,7,1) true (by decide +kernel) (by decide +kernel),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    signed_clause hs C45.terms (by simpa [C45.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [75, 68, 41], ⟨13, true, (369703/1000000)⟩⟩, ⟨.polynomial 1, [72, 67, 34], ⟨49, true, (391203/1000000)⟩⟩, ⟨.polynomial 2, [72, 70, 33], ⟨15, true, (369703/1000000)⟩⟩, ⟨.polynomial 3, [66, 59, 44], ⟨123, true, (309311/1000000)⟩⟩, ⟨.polynomial 4, [67, 56, 44], ⟨239, true, (309311/1000000)⟩⟩, ⟨.polynomial 5, [48, 43, 32], ⟨359, true, (149977/500000)⟩⟩, ⟨.polynomial 6, [79, 74, 78, 76, 25], ⟨46, true, (24053/250000)⟩⟩, ⟨.polynomial 7, [67, 59, 66, 61, 18], ⟨126, true, (48683/500000)⟩⟩]
def state0 : List Endpoint := [⟨126, true, (48683/500000)⟩, ⟨46, true, (24053/250000)⟩, ⟨359, true, (149977/500000)⟩, ⟨239, true, (309311/1000000)⟩, ⟨123, true, (309311/1000000)⟩, ⟨15, true, (369703/1000000)⟩, ⟨49, true, (391203/1000000)⟩, ⟨13, true, (369703/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [4, 54, 70, 57, 25], ⟨138, true, (31361/250000)⟩⟩, ⟨.polynomial 9, [54, 34, 50, 38, 11], ⟨139, true, (167159/1000000)⟩⟩, ⟨.polynomial 10, [51, 8, 35, 87, 0, 3, 30], ⟨369, true, (7519/62500)⟩⟩, ⟨.polynomial 11, [0, 94, 63, 87, 6, 81, 29], ⟨236, true, (170689/1000000)⟩⟩, ⟨.polynomial 12, [53, 81, 37, 88, 2, 82, 31], ⟨369, true, (155449/1000000)⟩⟩, ⟨.polynomial 13, [43, 75, 37, 77, 41, 9, 14], ⟨237, true, (12277/125000)⟩⟩, ⟨.polynomial 14, [57, 71, 52, 75, 8, 72, 31], ⟨579, true, (18259/125000)⟩⟩, ⟨.polynomial 15, [39, 80, 54, 75, 6, 73, 27], ⟨137, true, (151003/1000000)⟩⟩]
def state1 : List Endpoint := [⟨137, true, (151003/1000000)⟩, ⟨579, true, (18259/125000)⟩, ⟨237, true, (12277/125000)⟩, ⟨369, true, (155449/1000000)⟩, ⟨236, true, (170689/1000000)⟩, ⟨369, true, (7519/62500)⟩, ⟨139, true, (167159/1000000)⟩, ⟨138, true, (31361/250000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [92, 68, 60, 94, 86, 11, 37], ⟨259, true, (60349/200000)⟩⟩, ⟨.polynomial 17, [66, 69, 58, 74, 65, 71, 31], ⟨146, true, (37741/200000)⟩⟩, ⟨.polynomial 18, [78, 61, 73, 68, 76, 63, 34], ⟨147, true, (209309/1000000)⟩⟩, ⟨.polynomial 19, [77, 13, 70, 69, 76, 62, 35], ⟨479, true, (6039/40000)⟩⟩, ⟨.polynomial 20, [103, 61, 90, 16, 101, 65, 42], ⟨256, true, (81427/500000)⟩⟩, ⟨.polynomial 21, [82, 5, 57, 17, 79, 66, 28], ⟨257, true, (3359/25000)⟩⟩, ⟨.polynomial 22, [81, 12, 74, 71, 79, 63, 37], ⟨469, true, (214097/1000000)⟩⟩, ⟨.polynomial 23, [2, 13, 75, 68, 6, 64, 38], ⟨569, true, (88173/500000)⟩⟩]
def state2 : List Endpoint := [⟨569, true, (88173/500000)⟩, ⟨469, true, (214097/1000000)⟩, ⟨257, true, (3359/25000)⟩, ⟨256, true, (81427/500000)⟩, ⟨479, true, (6039/40000)⟩, ⟨147, true, (209309/1000000)⟩, ⟨146, true, (37741/200000)⟩, ⟨259, true, (60349/200000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [100, 48, 21, 63, 23, 52, 29], ⟨78, true, (74083/500000)⟩⟩, ⟨.polynomial 25, [95, 91, 1], ⟨59, true, (181173/500000)⟩⟩, ⟨.polynomial 26, [12, 84, 73], ⟨234, true, (35527/125000)⟩⟩, ⟨.polynomial 27, [13, 5, 70], ⟨235, true, (40697/125000)⟩⟩, ⟨.polynomial 28, [16, 20, 69], ⟨123, true, (72211/200000)⟩⟩, ⟨.polynomial 29, [17, 81, 16], ⟨239, true, (209569/500000)⟩⟩, ⟨.polynomial 30, [9, 82, 6], ⟨259, true, (2161/5000)⟩⟩, ⟨.polynomial 31, [23, 84, 57], ⟨127, true, (141683/500000)⟩⟩]
def state3 : List Endpoint := [⟨127, true, (141683/500000)⟩, ⟨259, true, (2161/5000)⟩, ⟨239, true, (209569/500000)⟩, ⟨123, true, (72211/200000)⟩, ⟨235, true, (40697/125000)⟩, ⟨234, true, (35527/125000)⟩, ⟨59, true, (181173/500000)⟩, ⟨78, true, (74083/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [75, 70, 17], ⟨359, true, (41509/125000)⟩⟩, ⟨.polynomial 33, [14, 65, 57], ⟨148, true, (395309/1000000)⟩⟩, ⟨.polynomial 34, [5, 42], ⟨237, true, (26549/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [57, 76, 103, 110, 108, 85, 72], ⟨456, true, (134119/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [58, 77, 104, 111, 11, 75, 60], ⟨678, true, (100773/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [56, 68, 105, 107, 121, 98, 97], ⟨246, true, (247503/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [57, 69, 106, 108, 118, 16, 6], ⟨267, true, (126157/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,3, false⟩, [57, 15, 105, 109, 124, 11, 9], ⟨236, true, (171729/1000000)⟩⟩]
def state4 : List Endpoint := [⟨236, true, (171729/1000000)⟩, ⟨267, true, (126157/1000000)⟩, ⟨246, true, (247503/1000000)⟩, ⟨678, true, (100773/1000000)⟩, ⟨456, true, (134119/1000000)⟩, ⟨237, true, (26549/200000)⟩, ⟨148, true, (395309/1000000)⟩, ⟨359, true, (41509/125000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨236, true, (171729/1000000)⟩, ⟨267, true, (126157/1000000)⟩, ⟨246, true, (247503/1000000)⟩, ⟨678, true, (100773/1000000)⟩, ⟨456, true, (134119/1000000)⟩, ⟨237, true, (26549/200000)⟩, ⟨148, true, (395309/1000000)⟩, ⟨359, true, (41509/125000)⟩, ⟨259, true, (2161/5000)⟩, ⟨123, true, (72211/200000)⟩, ⟨234, true, (35527/125000)⟩, ⟨59, true, (181173/500000)⟩, ⟨469, true, (214097/1000000)⟩, ⟨257, true, (3359/25000)⟩, ⟨256, true, (81427/500000)⟩, ⟨479, true, (6039/40000)⟩, ⟨147, true, (209309/1000000)⟩, ⟨146, true, (37741/200000)⟩, ⟨137, true, (151003/1000000)⟩, ⟨369, true, (155449/1000000)⟩, ⟨139, true, (167159/1000000)⟩, ⟨138, true, (31361/250000)⟩, ⟨126, true, (48683/500000)⟩, ⟨568, false, (8150874617/12600200000)⟩, ⟨158, false, (50474640249/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25534387033/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (51361471943/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (257795988543/1000000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (332739/1000000)⟩, ⟨135, true, (328507/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨346, true, (339161034723/1000000000000)⟩, ⟨134, true, (145812841/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (5437679/50200000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (166793750957/250000000000)⟩, ⟨245, true, (11639528057/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨14, true, (233371/500000)⟩, ⟨45, true, (12526359751/63001000000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (175651326449/1000000000000)⟩, ⟨35, true, (328507/500000)⟩, ⟨29, true, (5437679/50200000)⟩, ⟨28, true, (3144361/31375000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (11173057107/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 13, 14, 17, 18, 19, 20, 21, 22, 24, 27, 30, 31, 32, 40, 41, 43, 44, 45, 46, 47, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 62, 63, 64, 65, 68, 69, 70, 74, 75, 76, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 98, 100, 101, 102, 107, 110, 112, 113, 114, 115, 116, 118, 119, 121, 122, 123, 124, 125] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [38, 59, 66, 5, 81, 76, 73], ⟨57, true, (128593/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [39, 60, 67, 6, 15, 57, 5], ⟨567, true, (33231/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [40, 61, 68, 7, 10, 9, 50], ⟨579, true, (34897/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [40, 58, 16, 8, 68, 23, 49], ⟨179, true, (27031/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [40, 57, 26, 4, 67, 55, 0], ⟨679, true, (15393/125000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 3,5, true⟩, [40, 24, 69, 5, 42, 31], ⟨356, false, (659989/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [40, 23, 28, 8, 75, 64, 27], ⟨368, true, (102161/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [39, 19, 71, 9, 87, 79, 77], ⟨16, true, (26531/200000)⟩⟩]
def state5 : List Endpoint := [⟨16, true, (26531/200000)⟩, ⟨368, true, (102161/1000000)⟩, ⟨356, false, (659989/1000000)⟩, ⟨679, true, (15393/125000)⟩, ⟨179, true, (27031/250000)⟩, ⟨579, true, (34897/200000)⟩, ⟨567, true, (33231/200000)⟩, ⟨57, true, (128593/500000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [40, 20, 72, 10, 75, 73], ⟨126, true, (101377/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [37, 24, 60, 68, 62, 26, 53], ⟨167, true, (5199/50000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [37, 57, 28, 65, 68, 59, 16], ⟨478, true, (31269/250000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [36, 54, 0, 27, 21, 20, 80], ⟨237, true, (80571/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,6, true⟩, [37, 55, 1, 28, 72, 65, 5], ⟨367, true, (125949/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,2, false⟩, [36, 16, 58, 11, 94, 92, 91], ⟨27, true, (109871/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [37, 17, 59, 12, 90, 89, 88], ⟨37, true, (38549/200000)⟩⟩, ⟨.polynomial 0, [90, 7, 68], ⟨13, true, (200653/500000)⟩⟩]
def state6 : List Endpoint := [⟨13, true, (200653/500000)⟩, ⟨37, true, (38549/200000)⟩, ⟨27, true, (109871/1000000)⟩, ⟨367, true, (125949/1000000)⟩, ⟨237, true, (80571/500000)⟩, ⟨478, true, (31269/250000)⟩, ⟨167, true, (5199/50000)⟩, ⟨126, true, (101377/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 35, [4, 82, 75], ⟨234, true, (173571/500000)⟩⟩, ⟨.polynomial 3, [17, 8, 70], ⟨123, true, (183053/500000)⟩⟩, ⟨.polynomial 4, [18, 82, 37], ⟨239, true, (210089/500000)⟩⟩, ⟨.polynomial 36, [21, 83, 31], ⟨249, true, (2773/5000)⟩⟩, ⟨.polynomial 37, [11, 21, 10], ⟨127, true, (165757/500000)⟩⟩, ⟨.polynomial 38, [22, 85, 16], ⟨279, true, (342301/1000000)⟩⟩, ⟨.polynomial 39, [77, 9, 20], ⟨356, true, (24069/62500)⟩⟩, ⟨.polynomial 5, [78, 74, 20], ⟨359, true, (72097/200000)⟩⟩]
def state7 : List Endpoint := [⟨359, true, (72097/200000)⟩, ⟨356, true, (24069/62500)⟩, ⟨279, true, (342301/1000000)⟩, ⟨127, true, (165757/500000)⟩, ⟨249, true, (2773/5000)⟩, ⟨239, true, (210089/500000)⟩, ⟨123, true, (183053/500000)⟩, ⟨234, true, (173571/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 40, [100, 16, 8, 95, 64], ⟨36, true, (37721/200000)⟩⟩, ⟨.polynomial 8, [7, 83, 94, 86, 63], ⟨138, true, (133447/1000000)⟩⟩, ⟨.polynomial 11, [45, 107, 90, 102, 7, 97, 65], ⟨236, true, (196397/1000000)⟩⟩, ⟨.polynomial 12, [80, 38, 71, 103, 47, 98, 67], ⟨369, true, (167193/1000000)⟩⟩, ⟨.polynomial 15, [71, 11, 80, 95, 2, 94, 61], ⟨137, true, (40433/250000)⟩⟩, ⟨.polynomial 17, [90, 93, 82, 9, 89, 94, 64], ⟨146, true, (47259/250000)⟩⟩, ⟨.polynomial 41, [87, 94, 83, 38, 7, 95, 65], ⟨156, true, (7597/40000)⟩⟩, ⟨.polynomial 18, [98, 86, 10, 93, 97, 88, 68], ⟨147, true, (217923/1000000)⟩⟩]
def state8 : List Endpoint := [⟨147, true, (217923/1000000)⟩, ⟨156, true, (7597/40000)⟩, ⟨146, true, (47259/250000)⟩, ⟨137, true, (40433/250000)⟩, ⟨369, true, (167193/1000000)⟩, ⟨236, true, (196397/1000000)⟩, ⟨138, true, (133447/1000000)⟩, ⟨36, true, (37721/200000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨147, true, (217923/1000000)⟩, ⟨156, true, (7597/40000)⟩, ⟨146, true, (47259/250000)⟩, ⟨137, true, (40433/250000)⟩, ⟨369, true, (167193/1000000)⟩, ⟨236, true, (196397/1000000)⟩, ⟨138, true, (133447/1000000)⟩, ⟨36, true, (37721/200000)⟩, ⟨359, true, (72097/200000)⟩, ⟨356, true, (24069/62500)⟩, ⟨279, true, (342301/1000000)⟩, ⟨127, true, (165757/500000)⟩, ⟨249, true, (2773/5000)⟩, ⟨123, true, (183053/500000)⟩, ⟨234, true, (173571/500000)⟩, ⟨13, true, (200653/500000)⟩, ⟨37, true, (38549/200000)⟩, ⟨27, true, (109871/1000000)⟩, ⟨367, true, (125949/1000000)⟩, ⟨237, true, (80571/500000)⟩, ⟨478, true, (31269/250000)⟩, ⟨126, true, (101377/1000000)⟩, ⟨16, true, (26531/200000)⟩, ⟨356, false, (659989/1000000)⟩, ⟨57, true, (128593/500000)⟩, ⟨246, true, (247503/1000000)⟩, ⟨456, true, (134119/1000000)⟩, ⟨259, true, (2161/5000)⟩, ⟨139, true, (167159/1000000)⟩, ⟨568, false, (8150874617/12600200000)⟩, ⟨158, false, (50474640249/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (51361471943/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (257795988543/1000000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (328507/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (145812841/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (5437679/50200000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (166793750957/250000000000)⟩, ⟨245, true, (11639528057/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (12526359751/63001000000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (328507/500000)⟩, ⟨29, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (11173057107/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 26, 31, 34, 36, 40, 52, 55, 56, 57, 58, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 114, 115] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 20, [80, 58, 73, 13, 78, 61, 46], ⟨256, true, (170857/1000000)⟩⟩, ⟨.polynomial 42, [79, 29, 67, 16, 78, 59, 42], ⟨69, true, (47683/500000)⟩⟩, ⟨.polynomial 21, [72, 5, 57, 15, 70, 63, 36], ⟨257, true, (17831/125000)⟩⟩, ⟨.polynomial 22, [28, 31, 69, 67, 15, 61, 44], ⟨469, true, (44539/200000)⟩⟩, ⟨.polynomial 23, [3, 32, 70, 65, 31, 62, 45], ⟨569, true, (49189/250000)⟩⟩, ⟨.polynomial 43, [19, 53, 74, 62, 18, 25, 39], ⟨278, true, (159867/1000000)⟩⟩, ⟨.polynomial 44, [79, 28, 7], ⟨15, true, (20779/50000)⟩⟩, ⟨.polynomial 25, [80, 5, 2], ⟨59, true, (192561/500000)⟩⟩]
def state9 : List Endpoint := [⟨59, true, (192561/500000)⟩, ⟨15, true, (20779/50000)⟩, ⟨278, true, (159867/1000000)⟩, ⟨569, true, (49189/250000)⟩, ⟨469, true, (44539/200000)⟩, ⟨257, true, (17831/125000)⟩, ⟨69, true, (47683/500000)⟩, ⟨256, true, (170857/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 28, [13, 29, 66], ⟨123, true, (195387/500000)⟩⟩, ⟨.polynomial 29, [14, 75, 13], ⟨239, true, (45659/100000)⟩⟩, ⟨.polynomial 30, [9, 76, 5], ⟨259, true, (460613/1000000)⟩⟩, ⟨.polynomial 33, [11, 31, 59], ⟨148, true, (435999/1000000)⟩⟩, ⟨.polynomial 45, [5], ⟨13, true, (20779/50000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [60, 73, 37, 29, 85, 41, 64], ⟨179, true, (2869/25000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,1, false⟩, [60, 72, 36, 21, 7, 75], ⟨156, true, (23827/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 0,3, false⟩, [60, 0, 37, 88, 91, 2], ⟨36, true, (23827/125000)⟩⟩]
def state10 : List Endpoint := [⟨36, true, (23827/125000)⟩, ⟨156, true, (23827/125000)⟩, ⟨179, true, (2869/25000)⟩, ⟨13, true, (20779/50000)⟩, ⟨148, true, (435999/1000000)⟩, ⟨259, true, (460613/1000000)⟩, ⟨239, true, (45659/100000)⟩, ⟨123, true, (195387/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [61, 1, 38, 89, 97, 86, 85], ⟨246, true, (247857/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [62, 2, 39, 90, 34, 14, 28], ⟨267, true, (147691/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [61, 81, 86, 37, 98, 94, 92], ⟨57, true, (32199/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [62, 82, 87, 38, 18, 28, 45], ⟨567, true, (87331/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [63, 83, 88, 39, 9, 28, 73], ⟨579, true, (45623/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [62, 79, 42, 26, 15, 78, 69], ⟨678, true, (51211/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [63, 80, 43, 27, 32, 78, 8], ⟨679, true, (33651/250000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [63, 27, 89, 28, 102, 10, 95], ⟨16, true, (132841/1000000)⟩⟩]
def state11 : List Endpoint := [⟨16, true, (132841/1000000)⟩, ⟨679, true, (33651/250000)⟩, ⟨678, true, (51211/500000)⟩, ⟨579, true, (45623/250000)⟩, ⟨567, true, (87331/500000)⟩, ⟨57, true, (32199/125000)⟩, ⟨267, true, (147691/1000000)⟩, ⟨246, true, (247857/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [63, 26, 45, 7, 95, 86, 30], ⟨368, true, (104437/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [62, 21, 91, 8, 94, 92], ⟨126, true, (101421/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [62, 11, 0, 25, 94, 81, 26], ⟨467, true, (5959/50000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [60, 79, 30, 87, 89, 81, 15], ⟨478, true, (129393/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,2, false⟩, [51, 8, 46, 88, 110, 108, 106], ⟨27, true, (22279/200000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [61, 8, 85, 89, 87, 14, 78], ⟨167, true, (3283/31250)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [61, 78, 2, 30, 44, 21, 101], ⟨237, true, (175557/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [61, 79, 81, 83, 40, 89, 6], ⟨367, true, (130587/1000000)⟩⟩]
def state12 : List Endpoint := [⟨367, true, (130587/1000000)⟩, ⟨237, true, (175557/1000000)⟩, ⟨167, true, (3283/31250)⟩, ⟨27, true, (22279/200000)⟩, ⟨478, true, (129393/1000000)⟩, ⟨467, true, (5959/50000)⟩, ⟨126, true, (101421/1000000)⟩, ⟨368, true, (104437/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨367, true, (130587/1000000)⟩, ⟨237, true, (175557/1000000)⟩, ⟨167, true, (3283/31250)⟩, ⟨27, true, (22279/200000)⟩, ⟨478, true, (129393/1000000)⟩, ⟨467, true, (5959/50000)⟩, ⟨126, true, (101421/1000000)⟩, ⟨16, true, (132841/1000000)⟩, ⟨679, true, (33651/250000)⟩, ⟨678, true, (51211/500000)⟩, ⟨579, true, (45623/250000)⟩, ⟨567, true, (87331/500000)⟩, ⟨57, true, (32199/125000)⟩, ⟨267, true, (147691/1000000)⟩, ⟨246, true, (247857/1000000)⟩, ⟨36, true, (23827/125000)⟩, ⟨259, true, (460613/1000000)⟩, ⟨239, true, (45659/100000)⟩, ⟨59, true, (192561/500000)⟩, ⟨278, true, (159867/1000000)⟩, ⟨469, true, (44539/200000)⟩, ⟨369, true, (167193/1000000)⟩, ⟨236, true, (196397/1000000)⟩, ⟨356, false, (659989/1000000)⟩, ⟨456, true, (134119/1000000)⟩, ⟨139, true, (167159/1000000)⟩, ⟨568, false, (8150874617/12600200000)⟩, ⟨158, false, (50474640249/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (51361471943/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (257795988543/1000000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (328507/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (145812841/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (5437679/50200000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (166793750957/250000000000)⟩, ⟨245, true, (11639528057/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (12526359751/63001000000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (328507/500000)⟩, ⟨29, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (11173057107/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 21, 22, 24, 26, 28, 36, 37, 55, 58, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [26, 9, 47, 11, 73, 15, 72], ⟨37, true, (98167/500000)⟩⟩, ⟨.polynomial 0, [16, 8, 56], ⟨13, true, (416457/1000000)⟩⟩, ⟨.polynomial 35, [3, 67, 62], ⟨234, true, (361557/1000000)⟩⟩, ⟨.polynomial 3, [25, 9, 58], ⟨123, true, (195409/500000)⟩⟩, ⟨.polynomial 46, [69, 23, 8], ⟨248, true, (19113/50000)⟩⟩, ⟨.polynomial 36, [19, 68, 25], ⟨249, true, (17611/31250)⟩⟩, ⟨.polynomial 37, [12, 19, 8], ⟨127, true, (44271/125000)⟩⟩, ⟨.polynomial 38, [20, 70, 15], ⟨279, true, (75059/200000)⟩⟩]
def state13 : List Endpoint := [⟨279, true, (75059/200000)⟩, ⟨127, true, (44271/125000)⟩, ⟨249, true, (17611/31250)⟩, ⟨248, true, (19113/50000)⟩, ⟨123, true, (195409/500000)⟩, ⟨234, true, (361557/1000000)⟩, ⟨13, true, (416457/1000000)⟩, ⟨37, true, (98167/500000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 47, [68, 8, 13], ⟨346, true, (342767/1000000)⟩⟩, ⟨.polynomial 39, [66, 9, 20], ⟨356, true, (398249/1000000)⟩⟩, ⟨.polynomial 5, [67, 63, 20], ⟨359, true, (92123/250000)⟩⟩, ⟨.polynomial 8, [7, 70, 79, 72, 51], ⟨138, true, (136929/1000000)⟩⟩, ⟨.polynomial 11, [33, 89, 75, 85, 29, 82, 53], ⟨236, true, (102449/500000)⟩⟩, ⟨.polynomial 12, [68, 31, 59, 86, 38, 83, 55], ⟨369, true, (170403/1000000)⟩⟩, ⟨.polynomial 48, [71, 9, 68, 81, 70, 79, 54], ⟨578, true, (93003/1000000)⟩⟩, ⟨.polynomial 15, [60, 12, 69, 81, 3, 80, 50], ⟨137, true, (82127/500000)⟩⟩]
def state14 : List Endpoint := [⟨137, true, (82127/500000)⟩, ⟨578, true, (93003/1000000)⟩, ⟨369, true, (170403/1000000)⟩, ⟨236, true, (102449/500000)⟩, ⟨138, true, (136929/1000000)⟩, ⟨359, true, (92123/250000)⟩, ⟨356, true, (398249/1000000)⟩, ⟨346, true, (342767/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 16, [89, 79, 6, 90, 86, 33, 48], ⟨36, true, (48707/250000)⟩⟩, ⟨.polynomial 17, [78, 80, 72, 11, 8, 81, 54], ⟨146, true, (9533/50000)⟩⟩, ⟨.polynomial 41, [76, 81, 73, 34, 8, 82, 55], ⟨156, true, (7813/40000)⟩⟩, ⟨.polynomial 18, [85, 76, 12, 81, 84, 77, 58], ⟨147, true, (110819/500000)⟩⟩, ⟨.polynomial 20, [97, 75, 90, 16, 95, 78, 63], ⟨256, true, (174339/1000000)⟩⟩, ⟨.polynomial 42, [96, 46, 84, 19, 95, 76, 59], ⟨69, true, (97501/1000000)⟩⟩, ⟨.polynomial 21, [89, 6, 74, 18, 87, 80, 53], ⟨257, true, (145801/1000000)⟩⟩, ⟨.polynomial 22, [37, 48, 86, 84, 17, 78, 61], ⟨469, true, (112023/500000)⟩⟩]
def state15 : List Endpoint := [⟨469, true, (112023/500000)⟩, ⟨257, true, (145801/1000000)⟩, ⟨69, true, (97501/1000000)⟩, ⟨256, true, (174339/1000000)⟩, ⟨147, true, (110819/500000)⟩, ⟨156, true, (7813/40000)⟩, ⟨146, true, (9533/50000)⟩, ⟨36, true, (48707/250000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 23, [3, 49, 87, 82, 40, 79, 62], ⟨569, true, (100821/500000)⟩⟩, ⟨.polynomial 43, [22, 70, 91, 79, 21, 29, 56], ⟨278, true, (166847/1000000)⟩⟩, ⟨.polynomial 44, [96, 33, 7], ⟨15, true, (210583/500000)⟩⟩, ⟨.polynomial 25, [97, 5, 2], ⟨59, true, (392143/1000000)⟩⟩, ⟨.polynomial 28, [15, 34, 83], ⟨123, true, (399319/1000000)⟩⟩, ⟨.polynomial 29, [16, 92, 15], ⟨239, true, (468301/1000000)⟩⟩, ⟨.polynomial 30, [9, 93, 5], ⟨259, true, (468981/1000000)⟩⟩, ⟨.polynomial 33, [11, 35, 76], ⟨148, true, (444031/1000000)⟩⟩]
def state16 : List Endpoint := [⟨148, true, (444031/1000000)⟩, ⟨259, true, (468981/1000000)⟩, ⟨239, true, (468301/1000000)⟩, ⟨123, true, (399319/1000000)⟩, ⟨59, true, (392143/1000000)⟩, ⟨15, true, (210583/500000)⟩, ⟨278, true, (166847/1000000)⟩, ⟨569, true, (100821/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 45, [5], ⟨13, true, (210583/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [77, 90, 45, 32, 102, 58, 81], ⟨179, true, (57397/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [76, 15, 41, 104, 112, 101, 100], ⟨246, true, (247859/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,7, false⟩, [76, 10, 13, 105, 38, 12, 27], ⟨267, true, (2401/15625)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [76, 96, 101, 37, 113, 109, 107], ⟨57, true, (128899/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [77, 97, 102, 38, 16, 27, 61], ⟨567, true, (35401/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [78, 98, 103, 39, 7, 27, 88], ⟨579, true, (184799/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [77, 94, 45, 26, 13, 93, 84], ⟨678, true, (20681/200000)⟩⟩]
def state17 : List Endpoint := [⟨678, true, (20681/200000)⟩, ⟨579, true, (184799/1000000)⟩, ⟨567, true, (35401/200000)⟩, ⟨57, true, (128899/500000)⟩, ⟨267, true, (2401/15625)⟩, ⟨246, true, (247859/1000000)⟩, ⟨179, true, (57397/500000)⟩, ⟨13, true, (210583/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨678, true, (20681/200000)⟩, ⟨579, true, (184799/1000000)⟩, ⟨567, true, (35401/200000)⟩, ⟨57, true, (128899/500000)⟩, ⟨267, true, (2401/15625)⟩, ⟨246, true, (247859/1000000)⟩, ⟨179, true, (57397/500000)⟩, ⟨13, true, (210583/500000)⟩, ⟨148, true, (444031/1000000)⟩, ⟨259, true, (468981/1000000)⟩, ⟨239, true, (468301/1000000)⟩, ⟨123, true, (399319/1000000)⟩, ⟨59, true, (392143/1000000)⟩, ⟨278, true, (166847/1000000)⟩, ⟨469, true, (112023/500000)⟩, ⟨256, true, (174339/1000000)⟩, ⟨147, true, (110819/500000)⟩, ⟨156, true, (7813/40000)⟩, ⟨146, true, (9533/50000)⟩, ⟨36, true, (48707/250000)⟩, ⟨137, true, (82127/500000)⟩, ⟨578, true, (93003/1000000)⟩, ⟨369, true, (170403/1000000)⟩, ⟨236, true, (102449/500000)⟩, ⟨138, true, (136929/1000000)⟩, ⟨356, true, (398249/1000000)⟩, ⟨279, true, (75059/200000)⟩, ⟨234, true, (361557/1000000)⟩, ⟨367, true, (130587/1000000)⟩, ⟨126, true, (101421/1000000)⟩, ⟨356, false, (659989/1000000)⟩, ⟨456, true, (134119/1000000)⟩, ⟨139, true, (167159/1000000)⟩, ⟨568, false, (8150874617/12600200000)⟩, ⟨158, false, (50474640249/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (51361471943/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (257795988543/1000000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (328507/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (145812841/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (5437679/50200000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (166793750957/250000000000)⟩, ⟨245, true, (11639528057/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (12526359751/63001000000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (328507/500000)⟩, ⟨29, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (11173057107/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 32, 37, 40, 46, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [45, 61, 29, 23, 26, 59, 6], ⟨679, true, (17443/125000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [45, 23, 70, 24, 83, 8, 76], ⟨16, true, (133531/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [45, 20, 31, 7, 76, 67, 26], ⟨368, true, (52711/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [43, 20, 32, 18, 74, 61, 19], ⟨467, true, (30127/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [41, 59, 24, 67, 69, 61, 12], ⟨478, true, (26049/200000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,2, false⟩, [35, 7, 33, 68, 90, 88, 86], ⟨27, true, (112073/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [42, 7, 65, 69, 67, 23, 59], ⟨167, true, (105637/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [42, 59, 2, 23, 34, 18, 81], ⟨237, true, (179153/1000000)⟩⟩]
def state18 : List Endpoint := [⟨237, true, (179153/1000000)⟩, ⟨167, true, (105637/1000000)⟩, ⟨27, true, (112073/1000000)⟩, ⟨478, true, (26049/200000)⟩, ⟨467, true, (30127/250000)⟩, ⟨368, true, (52711/500000)⟩, ⟨16, true, (133531/1000000)⟩, ⟨679, true, (17443/125000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [42, 60, 29, 63, 33, 69, 5], ⟨367, true, (13243/100000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [42, 9, 30, 11, 88, 28, 87], ⟨37, true, (197797/1000000)⟩⟩, ⟨.polynomial 0, [29, 8, 71], ⟨13, true, (421359/1000000)⟩⟩, ⟨.polynomial 35, [3, 82, 77], ⟨234, true, (365153/1000000)⟩⟩, ⟨.polynomial 46, [83, 25, 7], ⟨248, true, (97523/250000)⟩⟩, ⟨.polynomial 36, [18, 82, 27], ⟨249, true, (112981/200000)⟩⟩, ⟨.polynomial 37, [43, 18, 7], ⟨127, true, (180361/500000)⟩⟩, ⟨.polynomial 38, [19, 84, 14], ⟨279, true, (12069/31250)⟩⟩]
def state19 : List Endpoint := [⟨279, true, (12069/31250)⟩, ⟨127, true, (180361/500000)⟩, ⟨249, true, (112981/200000)⟩, ⟨248, true, (97523/250000)⟩, ⟨234, true, (365153/1000000)⟩, ⟨13, true, (421359/1000000)⟩, ⟨37, true, (197797/1000000)⟩, ⟨367, true, (13243/100000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 47, [82, 7, 12], ⟨346, true, (172969/500000)⟩⟩, ⟨.polynomial 39, [80, 8, 19], ⟨356, true, (80487/200000)⟩⟩, ⟨.polynomial 5, [81, 77, 19], ⟨359, true, (370799/1000000)⟩⟩, ⟨.polynomial 8, [30, 84, 93, 86, 66], ⟨138, true, (138127/1000000)⟩⟩, ⟨.polynomial 11, [42, 103, 89, 99, 30, 96, 68], ⟨236, true, (20747/100000)⟩⟩, ⟨.polynomial 12, [82, 33, 74, 100, 53, 97, 70], ⟨369, true, (2678/15625)⟩⟩, ⟨.polynomial 48, [85, 9, 82, 95, 84, 93, 69], ⟨578, true, (47053/500000)⟩⟩, ⟨.polynomial 15, [75, 11, 83, 95, 3, 94, 65], ⟨137, true, (16493/100000)⟩⟩]
def state20 : List Endpoint := [⟨137, true, (16493/100000)⟩, ⟨578, true, (47053/500000)⟩, ⟨369, true, (2678/15625)⟩, ⟨236, true, (20747/100000)⟩, ⟨138, true, (138127/1000000)⟩, ⟨359, true, (370799/1000000)⟩, ⟨356, true, (80487/200000)⟩, ⟨346, true, (172969/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 16, [103, 93, 6, 104, 100, 34, 63], ⟨36, true, (196877/1000000)⟩⟩, ⟨.polynomial 17, [92, 94, 86, 11, 8, 95, 69], ⟨146, true, (191283/1000000)⟩⟩, ⟨.polynomial 41, [90, 95, 87, 35, 8, 96, 70], ⟨156, true, (196961/1000000)⟩⟩, ⟨.polynomial 18, [99, 90, 12, 95, 98, 91, 73], ⟨147, true, (222713/1000000)⟩⟩, ⟨.polynomial 20, [111, 89, 104, 39, 109, 92, 78], ⟨256, true, (175537/1000000)⟩⟩, ⟨.polynomial 42, [110, 61, 98, 18, 109, 90, 74], ⟨69, true, (6137/62500)⟩⟩, ⟨.polynomial 21, [103, 6, 88, 41, 101, 94, 68], ⟨257, true, (73423/500000)⟩⟩, ⟨.polynomial 22, [36, 63, 100, 98, 17, 92, 76], ⟨469, true, (224237/1000000)⟩⟩]
def state21 : List Endpoint := [⟨469, true, (224237/1000000)⟩, ⟨257, true, (73423/500000)⟩, ⟨69, true, (6137/62500)⟩, ⟨256, true, (175537/1000000)⟩, ⟨147, true, (222713/1000000)⟩, ⟨156, true, (196961/1000000)⟩, ⟨146, true, (191283/1000000)⟩, ⟨36, true, (196877/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨469, true, (224237/1000000)⟩, ⟨257, true, (73423/500000)⟩, ⟨69, true, (6137/62500)⟩, ⟨256, true, (175537/1000000)⟩, ⟨147, true, (222713/1000000)⟩, ⟨156, true, (196961/1000000)⟩, ⟨146, true, (191283/1000000)⟩, ⟨36, true, (196877/1000000)⟩, ⟨137, true, (16493/100000)⟩, ⟨578, true, (47053/500000)⟩, ⟨369, true, (2678/15625)⟩, ⟨236, true, (20747/100000)⟩, ⟨138, true, (138127/1000000)⟩, ⟨359, true, (370799/1000000)⟩, ⟨356, true, (80487/200000)⟩, ⟨279, true, (12069/31250)⟩, ⟨234, true, (365153/1000000)⟩, ⟨37, true, (197797/1000000)⟩, ⟨367, true, (13243/100000)⟩, ⟨237, true, (179153/1000000)⟩, ⟨27, true, (112073/1000000)⟩, ⟨478, true, (26049/200000)⟩, ⟨16, true, (133531/1000000)⟩, ⟨57, true, (128899/500000)⟩, ⟨259, true, (468981/1000000)⟩, ⟨123, true, (399319/1000000)⟩, ⟨126, true, (101421/1000000)⟩, ⟨356, false, (659989/1000000)⟩, ⟨456, true, (134119/1000000)⟩, ⟨139, true, (167159/1000000)⟩, ⟨568, false, (8150874617/12600200000)⟩, ⟨158, false, (50474640249/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (51361471943/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (257795988543/1000000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (328507/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (145812841/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (5437679/50200000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (166793750957/250000000000)⟩, ⟨245, true, (11639528057/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (12526359751/63001000000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (328507/500000)⟩, ⟨29, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (11173057107/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 20, 22, 23, 24, 26, 27, 30, 35, 41, 43, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 23, [3, 29, 66, 61, 24, 58, 42], ⟨569, true, (50781/250000)⟩⟩, ⟨.polynomial 43, [17, 50, 70, 58, 26, 22, 36], ⟨278, true, (21109/125000)⟩⟩, ⟨.polynomial 44, [75, 24, 7], ⟨15, true, (105873/250000)⟩⟩, ⟨.polynomial 25, [76, 5, 2], ⟨59, true, (98579/250000)⟩⟩, ⟨.polynomial 28, [15, 30, 62], ⟨123, true, (401891/1000000)⟩⟩, ⟨.polynomial 29, [16, 71, 15], ⟨239, true, (235931/500000)⟩⟩, ⟨.polynomial 30, [9, 72, 5], ⟨259, true, (471661/1000000)⟩⟩, ⟨.polynomial 33, [11, 28, 56], ⟨148, true, (222979/500000)⟩⟩]
def state22 : List Endpoint := [⟨148, true, (222979/500000)⟩, ⟨259, true, (471661/1000000)⟩, ⟨239, true, (235931/500000)⟩, ⟨123, true, (401891/1000000)⟩, ⟨59, true, (98579/250000)⟩, ⟨15, true, (105873/250000)⟩, ⟨278, true, (21109/125000)⟩, ⟨569, true, (50781/250000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 45, [5], ⟨13, true, (105873/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [57, 69, 32, 26, 81, 38, 60], ⟨179, true, (114811/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [56, 15, 32, 83, 91, 80, 79], ⟨246, true, (247867/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,7, false⟩, [56, 10, 13, 84, 31, 12, 26], ⟨267, true, (1247/8000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [56, 75, 80, 31, 92, 88, 86], ⟨57, true, (257849/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [57, 76, 81, 32, 16, 27, 41], ⟨567, true, (44441/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [58, 77, 82, 33, 7, 27, 67], ⟨579, true, (92751/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [57, 73, 41, 26, 13, 72, 64], ⟨678, true, (103691/1000000)⟩⟩]
def state23 : List Endpoint := [⟨678, true, (103691/1000000)⟩, ⟨579, true, (92751/500000)⟩, ⟨567, true, (44441/250000)⟩, ⟨57, true, (257849/1000000)⟩, ⟨267, true, (1247/8000)⟩, ⟨246, true, (247867/1000000)⟩, ⟨179, true, (114811/1000000)⟩, ⟨13, true, (105873/250000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [58, 74, 42, 27, 31, 72, 6], ⟨679, true, (35293/250000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [58, 27, 83, 28, 96, 8, 89], ⟨16, true, (66909/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [58, 24, 44, 7, 89, 80, 30], ⟨368, true, (105761/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [57, 19, 85, 8, 88, 86], ⟨126, true, (50711/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [57, 25, 0, 23, 88, 75, 24], ⟨467, true, (120929/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [55, 73, 29, 81, 83, 75, 13], ⟨478, true, (2609/20000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,2, false⟩, [49, 8, 40, 82, 104, 102, 100], ⟨27, true, (56171/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [56, 8, 79, 83, 81, 28, 73], ⟨167, true, (1323/12500)⟩⟩]
def state24 : List Endpoint := [⟨167, true, (1323/12500)⟩, ⟨27, true, (56171/500000)⟩, ⟨478, true, (2609/20000)⟩, ⟨467, true, (120929/1000000)⟩, ⟨126, true, (50711/500000)⟩, ⟨368, true, (105761/1000000)⟩, ⟨16, true, (66909/500000)⟩, ⟨679, true, (35293/250000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [56, 73, 2, 28, 40, 19, 95], ⟨237, true, (90063/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [56, 74, 34, 77, 39, 83, 6], ⟨367, true, (5321/40000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [56, 10, 35, 12, 102, 33, 101], ⟨37, true, (198519/1000000)⟩⟩, ⟨.polynomial 0, [34, 9, 85], ⟨13, true, (84739/200000)⟩⟩, ⟨.polynomial 2, [101, 10, 33], ⟨15, true, (423779/1000000)⟩⟩, ⟨.polynomial 35, [4, 97, 92], ⟨234, true, (183063/500000)⟩⟩, ⟨.polynomial 3, [41, 10, 88], ⟨123, true, (100473/250000)⟩⟩, ⟨.polynomial 46, [99, 29, 9], ⟨248, true, (196161/500000)⟩⟩]
def state25 : List Endpoint := [⟨248, true, (196161/500000)⟩, ⟨123, true, (100473/250000)⟩, ⟨234, true, (183063/500000)⟩, ⟨15, true, (423779/1000000)⟩, ⟨13, true, (84739/200000)⟩, ⟨37, true, (198519/1000000)⟩, ⟨367, true, (5321/40000)⟩, ⟨237, true, (90063/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨248, true, (196161/500000)⟩, ⟨123, true, (100473/250000)⟩, ⟨234, true, (183063/500000)⟩, ⟨15, true, (423779/1000000)⟩, ⟨13, true, (84739/200000)⟩, ⟨37, true, (198519/1000000)⟩, ⟨367, true, (5321/40000)⟩, ⟨237, true, (90063/500000)⟩, ⟨167, true, (1323/12500)⟩, ⟨27, true, (56171/500000)⟩, ⟨478, true, (2609/20000)⟩, ⟨467, true, (120929/1000000)⟩, ⟨126, true, (50711/500000)⟩, ⟨16, true, (66909/500000)⟩, ⟨679, true, (35293/250000)⟩, ⟨579, true, (92751/500000)⟩, ⟨567, true, (44441/250000)⟩, ⟨57, true, (257849/1000000)⟩, ⟨267, true, (1247/8000)⟩, ⟨246, true, (247867/1000000)⟩, ⟨259, true, (471661/1000000)⟩, ⟨239, true, (235931/500000)⟩, ⟨59, true, (98579/250000)⟩, ⟨469, true, (224237/1000000)⟩, ⟨369, true, (2678/15625)⟩, ⟨356, false, (659989/1000000)⟩, ⟨456, true, (134119/1000000)⟩, ⟨139, true, (167159/1000000)⟩, ⟨568, false, (8150874617/12600200000)⟩, ⟨158, false, (50474640249/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (51361471943/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (257795988543/1000000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (328507/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (145812841/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (5437679/50200000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (166793750957/250000000000)⟩, ⟨245, true, (11639528057/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (12526359751/63001000000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (328507/500000)⟩, ⟨29, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (11173057107/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 17, 18, 19, 20, 21, 25, 26, 28, 32, 42, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 36, [19, 63, 23], ⟨249, true, (35319/62500)⟩⟩, ⟨.polynomial 37, [13, 19, 9], ⟨127, true, (363137/1000000)⟩⟩, ⟨.polynomial 38, [20, 65, 16], ⟨279, true, (390047/1000000)⟩⟩, ⟨.polynomial 47, [63, 9, 14], ⟨346, true, (173477/500000)⟩⟩, ⟨.polynomial 39, [61, 10, 20], ⟨356, true, (403789/1000000)⟩⟩, ⟨.polynomial 5, [62, 58, 20], ⟨359, true, (185751/500000)⟩⟩, ⟨.polynomial 8, [7, 65, 74, 67, 47], ⟨138, true, (13849/100000)⟩⟩, ⟨.polynomial 11, [31, 84, 70, 80, 28, 77, 49], ⟨236, true, (41651/200000)⟩⟩]
def state26 : List Endpoint := [⟨236, true, (41651/200000)⟩, ⟨138, true, (13849/100000)⟩, ⟨359, true, (185751/500000)⟩, ⟨356, true, (403789/1000000)⟩, ⟨346, true, (173477/500000)⟩, ⟨279, true, (390047/1000000)⟩, ⟨127, true, (363137/1000000)⟩, ⟨249, true, (35319/62500)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 49, [55, 85, 71, 11, 72, 78, 50], ⟨126, true, (101667/1000000)⟩⟩, ⟨.polynomial 12, [64, 31, 56, 82, 36, 79, 52], ⟨369, true, (85849/500000)⟩⟩, ⟨.polynomial 48, [67, 10, 64, 77, 66, 75, 51], ⟨578, true, (4721/50000)⟩⟩, ⟨.polynomial 15, [57, 13, 65, 77, 4, 76, 47], ⟨137, true, (82559/500000)⟩⟩, ⟨.polynomial 16, [85, 75, 7, 86, 82, 33, 46], ⟨36, true, (197511/1000000)⟩⟩, ⟨.polynomial 17, [74, 76, 68, 12, 9, 77, 51], ⟨146, true, (95727/500000)⟩⟩, ⟨.polynomial 41, [72, 77, 69, 34, 9, 78, 52], ⟨156, true, (98743/500000)⟩⟩, ⟨.polynomial 18, [81, 72, 13, 77, 80, 73, 55], ⟨147, true, (22311/100000)⟩⟩]
def state27 : List Endpoint := [⟨147, true, (22311/100000)⟩, ⟨156, true, (98743/500000)⟩, ⟨146, true, (95727/500000)⟩, ⟨36, true, (197511/1000000)⟩, ⟨137, true, (82559/500000)⟩, ⟨578, true, (4721/50000)⟩, ⟨369, true, (85849/500000)⟩, ⟨126, true, (101667/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 20, [93, 71, 86, 17, 91, 74, 60], ⟨256, true, (1759/10000)⟩⟩, ⟨.polynomial 42, [92, 44, 80, 21, 91, 72, 56], ⟨69, true, (98521/1000000)⟩⟩, ⟨.polynomial 21, [85, 6, 70, 19, 83, 76, 51], ⟨257, true, (147159/1000000)⟩⟩, ⟨.polynomial 22, [38, 46, 82, 80, 18, 74, 58], ⟨469, true, (224267/1000000)⟩⟩, ⟨.polynomial 23, [3, 47, 83, 78, 40, 75, 59], ⟨569, true, (101797/500000)⟩⟩, ⟨.polynomial 43, [23, 67, 87, 75, 22, 31, 54], ⟨278, true, (42363/250000)⟩⟩, ⟨.polynomial 50, [9, 35, 77], ⟨13, true, (424329/1000000)⟩⟩, ⟨.polynomial 25, [93, 5, 2], ⟨59, true, (79023/200000)⟩⟩]
def state28 : List Endpoint := [⟨59, true, (79023/200000)⟩, ⟨13, true, (424329/1000000)⟩, ⟨278, true, (42363/250000)⟩, ⟨569, true, (101797/500000)⟩, ⟨469, true, (224267/1000000)⟩, ⟨257, true, (147159/1000000)⟩, ⟨69, true, (98521/1000000)⟩, ⟨256, true, (1759/10000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 28, [16, 15, 79], ⟨123, true, (201461/500000)⟩⟩, ⟨.polynomial 29, [17, 88, 15], ⟨239, true, (472953/1000000)⟩⟩, ⟨.polynomial 30, [9, 89, 5], ⟨259, true, (236247/500000)⟩⟩, ⟨.polynomial 33, [11, 37, 73], ⟨148, true, (2791/6250)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [73, 85, 45, 33, 97, 55, 76], ⟨179, true, (1794/15625)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [72, 14, 42, 99, 107, 96, 95], ⟨246, true, (24787/100000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,7, false⟩, [72, 9, 12, 100, 39, 11, 27], ⟨267, true, (156671/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [72, 91, 96, 38, 108, 104, 102], ⟨57, true, (257863/1000000)⟩⟩]
def state29 : List Endpoint := [⟨57, true, (257863/1000000)⟩, ⟨267, true, (156671/1000000)⟩, ⟨246, true, (24787/100000)⟩, ⟨179, true, (1794/15625)⟩, ⟨148, true, (2791/6250)⟩, ⟨259, true, (236247/500000)⟩, ⟨239, true, (472953/1000000)⟩, ⟨123, true, (201461/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [73, 92, 97, 39, 15, 27, 58], ⟨567, true, (35601/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [74, 93, 98, 40, 6, 27, 83], ⟨579, true, (185719/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [73, 89, 25, 26, 12, 88, 80], ⟨678, true, (25943/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [74, 90, 26, 27, 32, 88, 6], ⟨679, true, (141741/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [74, 26, 99, 28, 112, 13, 105], ⟨16, true, (133921/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [74, 23, 28, 7, 105, 96, 30], ⟨368, true, (13233/125000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [73, 23, 29, 21, 103, 90, 22], ⟨467, true, (7567/62500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [71, 88, 27, 96, 98, 90, 11], ⟨478, true, (65257/500000)⟩⟩]
def state30 : List Endpoint := [⟨478, true, (65257/500000)⟩, ⟨467, true, (7567/62500)⟩, ⟨368, true, (13233/125000)⟩, ⟨16, true, (133921/1000000)⟩, ⟨679, true, (141741/1000000)⟩, ⟨678, true, (25943/250000)⟩, ⟨579, true, (185719/1000000)⟩, ⟨567, true, (35601/200000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨478, true, (65257/500000)⟩, ⟨467, true, (7567/62500)⟩, ⟨368, true, (13233/125000)⟩, ⟨16, true, (133921/1000000)⟩, ⟨679, true, (141741/1000000)⟩, ⟨678, true, (25943/250000)⟩, ⟨579, true, (185719/1000000)⟩, ⟨567, true, (35601/200000)⟩, ⟨57, true, (257863/1000000)⟩, ⟨267, true, (156671/1000000)⟩, ⟨246, true, (24787/100000)⟩, ⟨259, true, (236247/500000)⟩, ⟨239, true, (472953/1000000)⟩, ⟨123, true, (201461/500000)⟩, ⟨59, true, (79023/200000)⟩, ⟨278, true, (42363/250000)⟩, ⟨469, true, (224267/1000000)⟩, ⟨147, true, (22311/100000)⟩, ⟨156, true, (98743/500000)⟩, ⟨36, true, (197511/1000000)⟩, ⟨578, true, (4721/50000)⟩, ⟨369, true, (85849/500000)⟩, ⟨126, true, (101667/1000000)⟩, ⟨356, true, (403789/1000000)⟩, ⟨234, true, (183063/500000)⟩, ⟨367, true, (5321/40000)⟩, ⟨356, false, (659989/1000000)⟩, ⟨456, true, (134119/1000000)⟩, ⟨139, true, (167159/1000000)⟩, ⟨568, false, (8150874617/12600200000)⟩, ⟨158, false, (50474640249/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (51361471943/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (257795988543/1000000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (328507/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (145812841/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (5437679/50200000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (166793750957/250000000000)⟩, ⟨245, true, (11639528057/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (328507/500000)⟩, ⟨29, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (11173057107/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 18, 20, 24, 25, 27, 29, 30, 31, 35, 42, 46, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 119] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 0,2, false⟩, [26, 7, 25, 58, 79, 77, 75], ⟨27, true, (112429/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [33, 7, 55, 59, 57, 19, 49], ⟨167, true, (6619/62500)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [33, 49, 2, 19, 26, 15, 71], ⟨237, true, (180451/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [33, 50, 23, 53, 26, 59, 5], ⟨367, true, (26643/200000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [33, 9, 24, 11, 77, 23, 76], ⟨37, true, (49683/250000)⟩⟩, ⟨.polynomial 0, [24, 8, 61], ⟨13, true, (26527/62500)⟩⟩, ⟨.polynomial 2, [77, 9, 24], ⟨15, true, (424407/1000000)⟩⟩, ⟨.polynomial 35, [4, 73, 68], ⟨234, true, (366451/1000000)⟩⟩]
def state31 : List Endpoint := [⟨234, true, (366451/1000000)⟩, ⟨15, true, (424407/1000000)⟩, ⟨13, true, (26527/62500)⟩, ⟨37, true, (49683/250000)⟩, ⟨367, true, (26643/200000)⟩, ⟨237, true, (180451/1000000)⟩, ⟨167, true, (6619/62500)⟩, ⟨27, true, (112429/1000000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 46, [74, 23, 8], ⟨248, true, (196483/500000)⟩⟩, ⟨.polynomial 36, [19, 73, 25], ⟨249, true, (565137/1000000)⟩⟩, ⟨.polynomial 37, [32, 19, 8], ⟨127, true, (182121/500000)⟩⟩, ⟨.polynomial 38, [20, 75, 15], ⟨279, true, (97853/250000)⟩⟩, ⟨.polynomial 47, [73, 8, 13], ⟨346, true, (347287/1000000)⟩⟩, ⟨.polynomial 39, [71, 9, 20], ⟨356, true, (20211/50000)⟩⟩, ⟨.polynomial 5, [72, 68, 20], ⟨359, true, (371719/1000000)⟩⟩, ⟨.polynomial 8, [28, 75, 84, 77, 57], ⟨138, true, (27727/200000)⟩⟩]
def state32 : List Endpoint := [⟨138, true, (27727/200000)⟩, ⟨359, true, (371719/1000000)⟩, ⟨356, true, (20211/50000)⟩, ⟨346, true, (347287/1000000)⟩, ⟨279, true, (97853/250000)⟩, ⟨127, true, (182121/500000)⟩, ⟨249, true, (565137/1000000)⟩, ⟨248, true, (196483/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 11, [37, 93, 80, 89, 28, 87, 59], ⟨236, true, (208497/1000000)⟩⟩, ⟨.polynomial 49, [65, 94, 81, 10, 82, 88, 60], ⟨126, true, (20351/200000)⟩⟩, ⟨.polynomial 12, [74, 32, 66, 91, 46, 89, 62], ⟨369, true, (171811/1000000)⟩⟩, ⟨.polynomial 48, [77, 10, 74, 87, 76, 85, 61], ⟨578, true, (94511/1000000)⟩⟩, ⟨.polynomial 15, [67, 12, 75, 87, 4, 86, 57], ⟨137, true, (2581/15625)⟩⟩, ⟨.polynomial 16, [94, 85, 7, 95, 92, 33, 56], ⟨36, true, (49427/250000)⟩⟩, ⟨.polynomial 17, [84, 86, 78, 12, 9, 87, 61], ⟨146, true, (95753/500000)⟩⟩, ⟨.polynomial 41, [82, 87, 79, 34, 9, 88, 62], ⟨156, true, (197651/1000000)⟩⟩]
def state33 : List Endpoint := [⟨156, true, (197651/1000000)⟩, ⟨146, true, (95753/500000)⟩, ⟨36, true, (49427/250000)⟩, ⟨137, true, (2581/15625)⟩, ⟨578, true, (94511/1000000)⟩, ⟨369, true, (171811/1000000)⟩, ⟨126, true, (20351/200000)⟩, ⟨236, true, (208497/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 18, [91, 82, 13, 87, 90, 83, 65], ⟨147, true, (223291/1000000)⟩⟩, ⟨.polynomial 20, [102, 81, 96, 38, 100, 84, 70], ⟨256, true, (35209/200000)⟩⟩, ⟨.polynomial 42, [101, 54, 90, 20, 100, 82, 66], ⟨69, true, (789/8000)⟩⟩, ⟨.polynomial 21, [95, 6, 80, 40, 93, 86, 61], ⟨257, true, (73641/500000)⟩⟩, ⟨.polynomial 22, [38, 56, 92, 90, 18, 84, 68], ⟨469, true, (14017/62500)⟩⟩, ⟨.polynomial 23, [3, 57, 93, 88, 40, 85, 69], ⟨569, true, (50937/250000)⟩⟩, ⟨.polynomial 43, [22, 77, 97, 85, 43, 30, 64], ⟨278, true, (169669/1000000)⟩⟩, ⟨.polynomial 50, [9, 34, 87], ⟨13, true, (424629/1000000)⟩⟩]
def state34 : List Endpoint := [⟨13, true, (424629/1000000)⟩, ⟨278, true, (169669/1000000)⟩, ⟨569, true, (50937/250000)⟩, ⟨469, true, (14017/62500)⟩, ⟨257, true, (73641/500000)⟩, ⟨69, true, (789/8000)⟩, ⟨256, true, (35209/200000)⟩, ⟨147, true, (223291/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨13, true, (424629/1000000)⟩, ⟨278, true, (169669/1000000)⟩, ⟨569, true, (50937/250000)⟩, ⟨469, true, (14017/62500)⟩, ⟨257, true, (73641/500000)⟩, ⟨69, true, (789/8000)⟩, ⟨256, true, (35209/200000)⟩, ⟨147, true, (223291/1000000)⟩, ⟨156, true, (197651/1000000)⟩, ⟨146, true, (95753/500000)⟩, ⟨36, true, (49427/250000)⟩, ⟨137, true, (2581/15625)⟩, ⟨578, true, (94511/1000000)⟩, ⟨369, true, (171811/1000000)⟩, ⟨126, true, (20351/200000)⟩, ⟨236, true, (208497/1000000)⟩, ⟨138, true, (27727/200000)⟩, ⟨359, true, (371719/1000000)⟩, ⟨356, true, (20211/50000)⟩, ⟨279, true, (97853/250000)⟩, ⟨234, true, (366451/1000000)⟩, ⟨37, true, (49683/250000)⟩, ⟨367, true, (26643/200000)⟩, ⟨237, true, (180451/1000000)⟩, ⟨27, true, (112429/1000000)⟩, ⟨478, true, (65257/500000)⟩, ⟨16, true, (133921/1000000)⟩, ⟨57, true, (257863/1000000)⟩, ⟨356, false, (659989/1000000)⟩, ⟨456, true, (134119/1000000)⟩, ⟨139, true, (167159/1000000)⟩, ⟨158, false, (50474640249/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (51361471943/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (257795988543/1000000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (328507/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (145812841/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (5437679/50200000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (166793750957/250000000000)⟩, ⟨245, true, (11639528057/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (328507/500000)⟩, ⟨29, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (11173057107/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 24, 27, 28, 29, 31, 32, 35, 40, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 107, 108, 109, 110, 111] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 25, [72, 5, 2], ⟨59, true, (395373/1000000)⟩⟩, ⟨.polynomial 28, [16, 15, 58], ⟨123, true, (100813/250000)⟩⟩, ⟨.polynomial 29, [17, 67, 15], ⟨239, true, (118327/250000)⟩⟩, ⟨.polynomial 30, [9, 68, 5], ⟨259, true, (472793/1000000)⟩⟩, ⟨.polynomial 33, [11, 29, 52], ⟨148, true, (89361/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [52, 64, 32, 26, 76, 35, 55], ⟨179, true, (114817/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [51, 14, 32, 78, 84, 75, 74], ⟨246, true, (247871/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,7, false⟩, [51, 9, 12, 79, 31, 11, 26], ⟨267, true, (156949/1000000)⟩⟩]
def state35 : List Endpoint := [⟨267, true, (156949/1000000)⟩, ⟨246, true, (247871/1000000)⟩, ⟨179, true, (114817/1000000)⟩, ⟨148, true, (89361/200000)⟩, ⟨259, true, (472793/1000000)⟩, ⟨239, true, (118327/250000)⟩, ⟨123, true, (100813/250000)⟩, ⟨59, true, (395373/1000000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [51, 70, 75, 31, 14, 26, 37], ⟨567, true, (178087/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [52, 71, 76, 32, 5, 26, 61], ⟨579, true, (185791/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [51, 67, 24, 25, 29, 65, 4], ⟨679, true, (141941/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [51, 24, 76, 26, 87, 11, 82], ⟨16, true, (66979/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [51, 21, 26, 5, 82, 73, 28], ⟨368, true, (21181/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [50, 21, 27, 19, 80, 67, 20], ⟨467, true, (24227/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [48, 65, 25, 73, 75, 67, 9], ⟨478, true, (6527/50000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,2, false⟩, [43, 6, 37, 74, 94, 92, 90], ⟨27, true, (112457/1000000)⟩⟩]
def state36 : List Endpoint := [⟨27, true, (112457/1000000)⟩, ⟨478, true, (6527/50000)⟩, ⟨467, true, (24227/200000)⟩, ⟨368, true, (21181/200000)⟩, ⟨16, true, (66979/500000)⟩, ⟨679, true, (141941/1000000)⟩, ⟨579, true, (185791/1000000)⟩, ⟨567, true, (178087/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [49, 6, 71, 75, 73, 24, 65], ⟨167, true, (4237/40000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [49, 65, 2, 24, 37, 15, 87], ⟨237, true, (180559/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [49, 66, 30, 69, 36, 75, 5], ⟨367, true, (66639/500000)⟩⟩, ⟨.polynomial 0, [29, 7, 76], ⟨13, true, (212333/500000)⟩⟩, ⟨.polynomial 2, [92, 8, 28], ⟨15, true, (424609/1000000)⟩⟩, ⟨.polynomial 35, [3, 88, 83], ⟨234, true, (366559/1000000)⟩⟩, ⟨.polynomial 46, [89, 23, 7], ⟨248, true, (393209/1000000)⟩⟩, ⟨.polynomial 36, [16, 88, 26], ⟨249, true, (565143/1000000)⟩⟩]
def state37 : List Endpoint := [⟨249, true, (565143/1000000)⟩, ⟨248, true, (393209/1000000)⟩, ⟨234, true, (366559/1000000)⟩, ⟨15, true, (424609/1000000)⟩, ⟨13, true, (212333/500000)⟩, ⟨367, true, (66639/500000)⟩, ⟨237, true, (180559/1000000)⟩, ⟨167, true, (4237/40000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 37, [38, 16, 7], ⟨127, true, (364629/1000000)⟩⟩, ⟨.polynomial 38, [17, 90, 14], ⟨279, true, (39189/100000)⟩⟩, ⟨.polynomial 47, [88, 7, 12], ⟨346, true, (347413/1000000)⟩⟩, ⟨.polynomial 39, [86, 8, 18], ⟨356, true, (80873/200000)⟩⟩, ⟨.polynomial 5, [87, 83, 18], ⟨359, true, (371791/1000000)⟩⟩, ⟨.polynomial 8, [27, 90, 99, 92, 72], ⟨138, true, (69341/500000)⟩⟩, ⟨.polynomial 11, [43, 107, 95, 103, 27, 102, 74], ⟨236, true, (208579/1000000)⟩⟩, ⟨.polynomial 49, [80, 108, 96, 10, 97, 103, 75], ⟨126, true, (12723/125000)⟩⟩]
def state38 : List Endpoint := [⟨126, true, (12723/125000)⟩, ⟨236, true, (208579/1000000)⟩, ⟨138, true, (69341/500000)⟩, ⟨359, true, (371791/1000000)⟩, ⟨356, true, (80873/200000)⟩, ⟨346, true, (347413/1000000)⟩, ⟨279, true, (39189/100000)⟩, ⟨127, true, (364629/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨126, true, (12723/125000)⟩, ⟨236, true, (208579/1000000)⟩, ⟨138, true, (69341/500000)⟩, ⟨359, true, (371791/1000000)⟩, ⟨356, true, (80873/200000)⟩, ⟨346, true, (347413/1000000)⟩, ⟨279, true, (39189/100000)⟩, ⟨127, true, (364629/1000000)⟩, ⟨249, true, (565143/1000000)⟩, ⟨248, true, (393209/1000000)⟩, ⟨234, true, (366559/1000000)⟩, ⟨13, true, (212333/500000)⟩, ⟨367, true, (66639/500000)⟩, ⟨237, true, (180559/1000000)⟩, ⟨27, true, (112457/1000000)⟩, ⟨478, true, (6527/50000)⟩, ⟨16, true, (66979/500000)⟩, ⟨246, true, (247871/1000000)⟩, ⟨179, true, (114817/1000000)⟩, ⟨259, true, (472793/1000000)⟩, ⟨239, true, (118327/250000)⟩, ⟨123, true, (100813/250000)⟩, ⟨59, true, (395373/1000000)⟩, ⟨356, false, (659989/1000000)⟩, ⟨456, true, (134119/1000000)⟩, ⟨139, true, (167159/1000000)⟩, ⟨158, false, (50474640249/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (51361471943/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨157, true, (257795988543/1000000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (328507/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (145812841/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (5437679/50200000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (166793750957/250000000000)⟩, ⟨245, true, (11639528057/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (328507/500000)⟩, ⟨29, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (11173057107/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 16, 17, 20, 25, 26, 28, 29, 30, 31, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.polynomial 12, [50, 22, 43, 66, 25, 65, 40], ⟨369, true, (171847/1000000)⟩⟩, ⟨.polynomial 48, [53, 10, 50, 63, 52, 61, 39], ⟨578, true, (18909/200000)⟩⟩, ⟨.polynomial 15, [44, 12, 51, 63, 4, 62, 35], ⟨137, true, (82603/500000)⟩⟩, ⟨.polynomial 16, [69, 61, 7, 70, 68, 23, 34], ⟨36, true, (197773/1000000)⟩⟩, ⟨.polynomial 17, [60, 62, 54, 12, 9, 63, 39], ⟨146, true, (7661/40000)⟩⟩, ⟨.polynomial 41, [58, 63, 55, 24, 9, 64, 40], ⟨156, true, (197709/1000000)⟩⟩, ⟨.polynomial 18, [67, 58, 13, 63, 66, 59, 43], ⟨147, true, (111677/500000)⟩⟩, ⟨.polynomial 20, [77, 57, 72, 28, 75, 60, 48], ⟨256, true, (176091/1000000)⟩⟩]
def state39 : List Endpoint := [⟨256, true, (176091/1000000)⟩, ⟨147, true, (111677/500000)⟩, ⟨156, true, (197709/1000000)⟩, ⟨146, true, (7661/40000)⟩, ⟨36, true, (197773/1000000)⟩, ⟨137, true, (82603/500000)⟩, ⟨578, true, (18909/200000)⟩, ⟨369, true, (171847/1000000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 42, [76, 33, 66, 19, 75, 58, 44], ⟨69, true, (49329/500000)⟩⟩, ⟨.polynomial 21, [71, 6, 56, 30, 69, 62, 39], ⟨257, true, (147321/1000000)⟩⟩, ⟨.polynomial 22, [27, 35, 68, 66, 18, 60, 46], ⟨469, true, (224273/1000000)⟩⟩, ⟨.polynomial 23, [3, 36, 69, 64, 30, 61, 47], ⟨569, true, (101901/500000)⟩⟩, ⟨.polynomial 43, [22, 54, 73, 61, 33, 27, 42], ⟨278, true, (169741/1000000)⟩⟩, ⟨.polynomial 50, [9, 29, 63], ⟨13, true, (424731/1000000)⟩⟩, ⟨.polynomial 25, [79, 5, 2], ⟨59, true, (19773/50000)⟩⟩, ⟨.polynomial 28, [16, 15, 65], ⟨123, true, (403363/1000000)⟩⟩]
def state40 : List Endpoint := [⟨123, true, (403363/1000000)⟩, ⟨59, true, (19773/50000)⟩, ⟨13, true, (424731/1000000)⟩, ⟨278, true, (169741/1000000)⟩, ⟨569, true, (101901/500000)⟩, ⟨469, true, (224273/1000000)⟩, ⟨257, true, (147321/1000000)⟩, ⟨69, true, (49329/500000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 29, [17, 74, 15], ⟨239, true, (236713/500000)⟩⟩, ⟨.polynomial 30, [9, 75, 5], ⟨259, true, (472893/1000000)⟩⟩, ⟨.polynomial 33, [11, 33, 60], ⟨148, true, (223447/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [59, 13, 35, 84, 90, 81, 80], ⟨246, true, (3873/15625)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,7, false⟩, [59, 8, 11, 85, 34, 10, 26], ⟨267, true, (157043/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [59, 76, 81, 34, 13, 25, 45], ⟨567, true, (89057/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [60, 77, 82, 35, 4, 25, 67], ⟨579, true, (23227/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [59, 73, 23, 24, 29, 71, 41], ⟨679, true, (142011/1000000)⟩⟩]
def state41 : List Endpoint := [⟨679, true, (142011/1000000)⟩, ⟨579, true, (23227/125000)⟩, ⟨567, true, (89057/500000)⟩, ⟨267, true, (157043/1000000)⟩, ⟨246, true, (3873/15625)⟩, ⟨148, true, (223447/500000)⟩, ⟨259, true, (472893/1000000)⟩, ⟨239, true, (236713/500000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [59, 23, 82, 25, 93, 10, 88], ⟨16, true, (133971/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [59, 20, 25, 5, 88, 79, 27], ⟨368, true, (52959/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [58, 20, 26, 18, 86, 73, 19], ⟨467, true, (30289/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [56, 71, 24, 79, 81, 73, 8], ⟨478, true, (130549/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,2, false⟩, [51, 6, 40, 80, 100, 98, 96], ⟨27, true, (56233/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [57, 6, 77, 81, 79, 23, 72], ⟨167, true, (26483/250000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [57, 72, 2, 23, 40, 14, 93], ⟨237, true, (36119/200000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [57, 73, 29, 75, 35, 81, 5], ⟨367, true, (133299/1000000)⟩⟩]
def state42 : List Endpoint := [⟨367, true, (133299/1000000)⟩, ⟨237, true, (36119/200000)⟩, ⟨167, true, (26483/250000)⟩, ⟨27, true, (56233/500000)⟩, ⟨478, true, (130549/1000000)⟩, ⟨467, true, (30289/250000)⟩, ⟨368, true, (52959/500000)⟩, ⟨16, true, (133971/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨367, true, (133299/1000000)⟩, ⟨237, true, (36119/200000)⟩, ⟨167, true, (26483/250000)⟩, ⟨27, true, (56233/500000)⟩, ⟨478, true, (130549/1000000)⟩, ⟨467, true, (30289/250000)⟩, ⟨16, true, (133971/1000000)⟩, ⟨679, true, (142011/1000000)⟩, ⟨579, true, (23227/125000)⟩, ⟨567, true, (89057/500000)⟩, ⟨267, true, (157043/1000000)⟩, ⟨246, true, (3873/15625)⟩, ⟨259, true, (472893/1000000)⟩, ⟨239, true, (236713/500000)⟩, ⟨123, true, (403363/1000000)⟩, ⟨59, true, (19773/50000)⟩, ⟨278, true, (169741/1000000)⟩, ⟨469, true, (224273/1000000)⟩, ⟨156, true, (197709/1000000)⟩, ⟨36, true, (197773/1000000)⟩, ⟨369, true, (171847/1000000)⟩, ⟨126, true, (12723/125000)⟩, ⟨456, true, (134119/1000000)⟩, ⟨139, true, (167159/1000000)⟩, ⟨158, false, (50474640249/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (51361471943/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨157, true, (257795988543/1000000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (328507/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (145812841/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (5437679/50200000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (166793750957/250000000000)⟩, ⟨245, true, (11639528057/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (328507/500000)⟩, ⟨29, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 19, 21, 26, 28, 31, 32, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.polynomial 0, [19, 6, 48], ⟨13, true, (53093/125000)⟩⟩, ⟨.polynomial 2, [64, 7, 19], ⟨15, true, (10617/25000)⟩⟩, ⟨.polynomial 35, [3, 60, 55], ⟨234, true, (73319/200000)⟩⟩, ⟨.polynomial 46, [61, 19, 7], ⟨248, true, (39329/100000)⟩⟩, ⟨.polynomial 36, [15, 60, 21], ⟨249, true, (113029/200000)⟩⟩, ⟨.polynomial 37, [26, 15, 7], ⟨127, true, (364759/1000000)⟩⟩, ⟨.polynomial 38, [16, 62, 13], ⟨279, true, (196027/500000)⟩⟩, ⟨.polynomial 47, [60, 7, 12], ⟨346, true, (69491/200000)⟩⟩]
def state43 : List Endpoint := [⟨346, true, (69491/200000)⟩, ⟨279, true, (196027/500000)⟩, ⟨127, true, (364759/1000000)⟩, ⟨249, true, (113029/200000)⟩, ⟨248, true, (39329/100000)⟩, ⟨234, true, (73319/200000)⟩, ⟨15, true, (10617/25000)⟩, ⟨13, true, (53093/125000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 39, [58, 8, 17], ⟨356, true, (404413/1000000)⟩⟩, ⟨.polynomial 5, [59, 55, 17], ⟨359, true, (46477/125000)⟩⟩, ⟨.polynomial 8, [24, 62, 71, 64, 46], ⟨138, true, (138697/1000000)⟩⟩, ⟨.polynomial 11, [31, 79, 67, 75, 24, 74, 48], ⟨236, true, (104303/500000)⟩⟩, ⟨.polynomial 49, [53, 80, 68, 10, 69, 75, 49], ⟨126, true, (50897/500000)⟩⟩, ⟨.polynomial 12, [61, 28, 54, 77, 36, 76, 51], ⟨369, true, (8593/50000)⟩⟩, ⟨.polynomial 48, [64, 10, 61, 74, 63, 72, 50], ⟨578, true, (94557/1000000)⟩⟩, ⟨.polynomial 15, [55, 12, 62, 74, 4, 73, 46], ⟨137, true, (165213/1000000)⟩⟩]
def state44 : List Endpoint := [⟨137, true, (165213/1000000)⟩, ⟨578, true, (94557/1000000)⟩, ⟨369, true, (8593/50000)⟩, ⟨126, true, (50897/500000)⟩, ⟨236, true, (104303/500000)⟩, ⟨138, true, (138697/1000000)⟩, ⟨359, true, (46477/125000)⟩, ⟨356, true, (404413/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 16, [80, 72, 7, 81, 79, 29, 45], ⟨36, true, (98897/500000)⟩⟩, ⟨.polynomial 17, [71, 73, 65, 12, 9, 74, 50], ⟨146, true, (191531/1000000)⟩⟩, ⟨.polynomial 41, [69, 74, 66, 30, 9, 75, 51], ⟨156, true, (6179/31250)⟩⟩, ⟨.polynomial 18, [78, 69, 13, 74, 77, 70, 54], ⟨147, true, (13961/62500)⟩⟩, ⟨.polynomial 20, [88, 68, 83, 34, 86, 71, 59], ⟨256, true, (176107/1000000)⟩⟩, ⟨.polynomial 42, [87, 44, 77, 20, 86, 69, 55], ⟨69, true, (98669/1000000)⟩⟩, ⟨.polynomial 21, [82, 6, 67, 36, 80, 73, 50], ⟨257, true, (29467/200000)⟩⟩, ⟨.polynomial 23, [2, 46, 79, 74, 35, 71, 57], ⟨569, true, (10191/50000)⟩⟩]
def state45 : List Endpoint := [⟨569, true, (10191/50000)⟩, ⟨257, true, (29467/200000)⟩, ⟨69, true, (98669/1000000)⟩, ⟨256, true, (176107/1000000)⟩, ⟨147, true, (13961/62500)⟩, ⟨156, true, (6179/31250)⟩, ⟨146, true, (191531/1000000)⟩, ⟨36, true, (98897/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 50, [7, 30, 72], ⟨13, true, (84953/200000)⟩⟩, ⟨.polynomial 28, [13, 12, 73], ⟨123, true, (2017/5000)⟩⟩, ⟨.polynomial 29, [14, 82, 12], ⟨239, true, (236733/500000)⟩⟩, ⟨.polynomial 30, [6, 83, 3], ⟨259, true, (472927/1000000)⟩⟩, ⟨.polynomial 33, [8, 32, 68], ⟨148, true, (17877/40000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,7, false⟩, [66, 5, 7, 92, 32, 6, 22], ⟨267, true, (39269/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [66, 83, 88, 31, 9, 21, 52], ⟨567, true, (178123/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [67, 84, 89, 32, 3, 21, 74], ⟨579, true, (5807/31250)⟩⟩]
def state46 : List Endpoint := [⟨579, true, (5807/31250)⟩, ⟨567, true, (178123/1000000)⟩, ⟨267, true, (39269/250000)⟩, ⟨148, true, (17877/40000)⟩, ⟨259, true, (472927/1000000)⟩, ⟨239, true, (236733/500000)⟩, ⟨123, true, (2017/5000)⟩, ⟨13, true, (84953/200000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨579, true, (5807/31250)⟩, ⟨567, true, (178123/1000000)⟩, ⟨267, true, (39269/250000)⟩, ⟨148, true, (17877/40000)⟩, ⟨259, true, (472927/1000000)⟩, ⟨239, true, (236733/500000)⟩, ⟨123, true, (2017/5000)⟩, ⟨13, true, (84953/200000)⟩, ⟨147, true, (13961/62500)⟩, ⟨156, true, (6179/31250)⟩, ⟨146, true, (191531/1000000)⟩, ⟨137, true, (165213/1000000)⟩, ⟨578, true, (94557/1000000)⟩, ⟨369, true, (8593/50000)⟩, ⟨126, true, (50897/500000)⟩, ⟨236, true, (104303/500000)⟩, ⟨138, true, (138697/1000000)⟩, ⟨356, true, (404413/1000000)⟩, ⟨234, true, (73319/200000)⟩, ⟨246, true, (3873/15625)⟩, ⟨158, false, (50474640249/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (51361471943/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨157, true, (257795988543/1000000000000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (328507/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (145812841/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (5437679/50200000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (166793750957/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (328507/500000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 6, 7, 12, 13, 14, 16, 17, 18, 19, 20, 21, 23, 29, 43, 56, 57, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 98, 99, 100] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [28, 13, 48, 15, 57, 7, 53], ⟨16, true, (5359/40000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [28, 11, 15, 20, 53, 45, 17], ⟨368, true, (105923/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [25, 38, 13, 44, 46, 39, 5], ⟨478, true, (130553/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [25, 3, 42, 45, 44, 12, 38], ⟨167, true, (52967/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [25, 38, 1, 12, 22, 10, 56], ⟨237, true, (2822/15625)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [25, 39, 17, 41, 22, 46, 3], ⟨367, true, (133307/1000000)⟩⟩, ⟨.polynomial 2, [60, 5, 15], ⟨15, true, (424703/1000000)⟩⟩, ⟨.polynomial 35, [2, 57, 52], ⟨234, true, (22913/62500)⟩⟩]
def state47 : List Endpoint := [⟨234, true, (22913/62500)⟩, ⟨15, true, (424703/1000000)⟩, ⟨367, true, (133307/1000000)⟩, ⟨237, true, (2822/15625)⟩, ⟨167, true, (52967/500000)⟩, ⟨478, true, (130553/1000000)⟩, ⟨368, true, (105923/1000000)⟩, ⟨16, true, (5359/40000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 37, [22, 10, 4], ⟨127, true, (91201/250000)⟩⟩, ⟨.polynomial 39, [51, 3, 10], ⟨356, true, (40443/100000)⟩⟩, ⟨.polynomial 8, [16, 54, 62, 56, 41], ⟨138, true, (69351/500000)⟩⟩, ⟨.polynomial 11, [24, 69, 59, 66, 16, 65, 43], ⟨236, true, (26077/125000)⟩⟩, ⟨.polynomial 49, [47, 70, 60, 5, 61, 66, 44], ⟨126, true, (101797/1000000)⟩⟩, ⟨.polynomial 15, [47, 5, 53, 64, 2, 63, 39], ⟨137, true, (5163/31250)⟩⟩, ⟨.polynomial 41, [57, 62, 55, 18, 4, 63, 42], ⟨156, true, (39547/200000)⟩⟩, ⟨.polynomial 18, [66, 57, 6, 62, 65, 58, 45], ⟨147, true, (223383/1000000)⟩⟩]
def state48 : List Endpoint := [⟨147, true, (223383/1000000)⟩, ⟨156, true, (39547/200000)⟩, ⟨137, true, (5163/31250)⟩, ⟨126, true, (101797/1000000)⟩, ⟨236, true, (26077/125000)⟩, ⟨138, true, (69351/500000)⟩, ⟨356, true, (40443/100000)⟩, ⟨127, true, (91201/250000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨147, true, (223383/1000000)⟩, ⟨156, true, (39547/200000)⟩, ⟨137, true, (5163/31250)⟩, ⟨126, true, (101797/1000000)⟩, ⟨236, true, (26077/125000)⟩, ⟨234, true, (22913/62500)⟩, ⟨478, true, (130553/1000000)⟩, ⟨123, true, (2017/5000)⟩, ⟨148, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (51361471943/63001000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨178, true, (93/1000)⟩, ⟨157, true, (257795988543/1000000000000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (328507/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (166793750957/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 8, 13, 22, 37, 39, 40, 41, 45, 49, 50, 52, 53, 54, 56, 57, 58, 59, 60, 61, 66, 67, 68, 70, 72, 74] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.polynomial 20, [29, 19, 27, 7, 28, 21, 13], ⟨256, true, (11007/62500)⟩⟩, ⟨.polynomial 43, [6, 15, 26, 19, 8, 7, 11], ⟨278, true, (6791/40000)⟩⟩, ⟨.polynomial 28, [6, 5, 21], ⟨123, true, (403413/1000000)⟩⟩, ⟨.polynomial 33, [3, 9, 17], ⟨148, true, (55867/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [16, 23, 7, 8, 2, 22, 18], ⟨678, true, (51909/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [16, 6, 8, 4, 29, 22, 5], ⟨467, true, (24233/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [15, 21, 8, 26, 28, 22, 2], ⟨478, true, (65277/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [15, 21, 0, 7, 12, 4, 33], ⟨237, true, (45153/250000)⟩⟩]
def state49 : List Endpoint := [⟨237, true, (45153/250000)⟩, ⟨478, true, (65277/500000)⟩, ⟨467, true, (24233/200000)⟩, ⟨678, true, (51909/500000)⟩, ⟨148, true, (55867/125000)⟩, ⟨123, true, (403413/1000000)⟩, ⟨278, true, (6791/40000)⟩, ⟨256, true, (11007/62500)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 35, [0, 32, 31], ⟨234, true, (91653/250000)⟩⟩, ⟨.polynomial 51, [3, 2, 4], ⟨468, true, (355537/1000000)⟩⟩, ⟨.polynomial 43, [1, 24, 35, 28, 7, 3, 20], ⟨278, true, (169777/1000000)⟩⟩, ⟨.polynomial 52, [35, 0, 4], ⟨248, true, (393331/1000000)⟩⟩]
def state50 : List Endpoint := [⟨248, true, (393331/1000000)⟩, ⟨278, true, (169777/1000000)⟩, ⟨468, true, (355537/1000000)⟩, ⟨234, true, (91653/250000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-393331/1000000),[])]
def factor1 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-355537/1000000),[])]
def factor2 : Polynomial := [(-1,[8, 11]), (1,[7, 8]), (1,[6, 11]), (1,[9, 10]), (-1,[6, 9]), (-1,[7, 10]), ((-51909/500000),[])]
def factor3 : Polynomial := [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3]
theorem coordinateFactors_hold (_p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state50, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨248, true, (393331/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((393331/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (355537/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((355537/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨678, true, (51909/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) false hs (by decide) (by decide +kernel)
    change (((51909/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨247, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,7)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(266629/1000000)), ((31/251),(380603/1000000)), ((328507/500000),(220/251)), ((577289/1000000),(220/251)), ((328507/500000),(220/251)), ((733371/1000000),(220/251)), ((43301/200000),(12971/40000)), ((89223/200000),(110777/200000)), ((271387/500000),(156699/200000)), ((78291/250000),(110777/200000)), ((101431/125000),1), ((31/251),(205967/500000)), ((31/251),(365079/1000000)), ((175409/200000),1)]

def cutGroup0 : List Cut := [⟨0,3,true,(28613/50000)⟩, ⟨0,11,false,(21387/50000)⟩, ⟨1,3,true,(577289/1000000)⟩, ⟨1,11,false,(422711/1000000)⟩, ⟨2,9,true,(78291/250000)⟩, ⟨2,11,false,(205967/500000)⟩, ⟨3,8,true,(271387/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmpmmppp.Stage1.terminalBox cutGroup0 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmpmmppp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state50, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : BoundsRpmpmmppp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hAFP hAEQ hAPS hBEQ hBHP hBPS hCFQ hCQS hHQR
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
  have hkept26 := retain_endpoints hstate25 retainChecked26
  have hstate26 := replayWithCorners_sound hs hx hr hkept26 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hkept31 := retain_endpoints hstate30 retainChecked31
  have hstate31 := replayWithCorners_sound hs hx hr hkept31 checked31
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
  have hkept47 := retain_endpoints hstate46 retainChecked47
  have hstate47 := replayWithCorners_sound hs hx hr hkept47 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hkept49 := retain_endpoints hstate48 retainChecked49
  have hstate49 := replayWithCorners_sound hs hx hr hkept49 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  exact coordinate_bounds p hbox hs hstate50


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (5,7,2) false, Bracket.fact (6,8,9) true, Bracket.fact (1,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,5,6) true, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) true, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) true, Bracket.fact (0,4,7) false, Bracket.fact (0,6,9) true, Bracket.fact (2,4,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) true :: Bracket.fact (0,4,7) false :: Bracket.fact (0,6,9) true :: Bracket.fact (2,4,7) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) true :: Bracket.fact (1,7,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) true hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) false hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,9) true hAPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) false hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-21911679417/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,4,6) true) := by
    apply Bracket.fact_intro (0,4,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 6 false
            [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6])] ((183510925491/10040000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,4,6) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,5,7) false) := by
    apply Bracket.fact_intro (0,5,7) false
    have hl := p.domain.abs_clearance (a := 0) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 7 true
            [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8])] ((-310322529/3150050000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,5,7) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-5661170019/25000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 6 false
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((-8467503/39375625))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 6 false
            [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1])] ((-934646395311/25100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,5,6) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-238122666333/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,1,7) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-1999599148437/10040000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,6,8) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((7082371946179/125500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,7,8) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((-147092822631/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-332739/1000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 6 9 true
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((184485781377/50200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb12 := (Bracket.fact (3,6,9) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-2575304582477/12550000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb13 := (Bracket.fact (4,6,9) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-9969795483/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb14 := (Bracket.fact (4,7,9) false) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-66141954171/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (5,6,8) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((1053309369859/25100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb16 := (Bracket.fact (5,7,8) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    apply Bracket.fact_intro (1,6,8) true
    have hl := p.domain.abs_clearance (a := 1) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((13082226649547/251000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb17 := (Bracket.fact (1,6,8) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-894967637396661/12600200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb18 := (Bracket.fact (6,8,9) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  let tb19 := (Bracket.fact (5,7,2) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨1, .hull 4, .central true, .hull 3, false, false⟩]) ht18 (by rfl)
  exact ht19

def seeds : List Endpoint := [⟨568, false, (8150874617/12600200000)⟩, ⟨158, false, (50474640249/63001000000)⟩, ⟨156, false, (1051548539/2520040000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25534387033/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨127, false, (8150874617/12600200000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (51361471943/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨36, false, (1051548539/2520040000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (4647608133/40000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (5252882073/20000000000)⟩, ⟨156, true, (175651326449/1000000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨469, true, (2575304582477/12550000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (332739/1000000)⟩, ⟨135, true, (328507/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨346, true, (345097763961/1000000000000)⟩, ⟨134, true, (149738081/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (5437679/50200000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (552200876301/1000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (8467503/39375625)⟩, ⟨124, true, (336982861277/500000000000)⟩, ⟨245, true, (11639528057/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (24662218653/200000000000)⟩, ⟨235, true, (279/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (10105197671/100000000000)⟩, ⟨59, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (233371/500000)⟩, ⟨45, true, (12526359751/63001000000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (175651326449/1000000000000)⟩, ⟨35, true, (328507/500000)⟩, ⟨34, true, (52916795858273/125500000000000)⟩, ⟨29, true, (5437679/50200000)⟩, ⟨28, true, (3144361/31375000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (11311885709/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,6,8) true (8150874617/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 true
              [(1,[6, 11]), (-1,[6]), (-1,[4, 11]), (-1,[7, 10]), (1,[4, 7]), (1,[10])] ((8150874617/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (50474640249/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((50474640249/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,6) true (1051548539/2520040000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 6 true
              [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6])] ((1051548539/2520040000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (25534387033/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((25534387033/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,7) false (8150874617/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 false
              [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5])] ((8150874617/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (51361471943/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((51361471943/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,6) true (1051548539/2520040000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 true
              [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6])] ((1051548539/2520040000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,7,9) false (4647608133/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 9 true
              [(1,[8, 13]), (-1,[8]), (-1,[4, 13]), (-1,[9, 12]), (1,[4, 9]), (1,[12])] ((-4647608133/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,7) true (5252882073/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 7 false
              [(1,[4, 9]), (1,[5, 8]), (-1,[4, 5]), (-1,[8])] ((-5252882073/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (5,1,6) true (175651326449/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 6 false
              [(1,[4, 7]), (1,[5, 6]), (-1,[4, 5]), (-1,[6])] ((-175651326449/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,6,9) false (2575304582477/12550000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
              [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-2575304582477/12550000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,6) true (332739/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 false
              [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-332739/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,5,1) true (328507/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-328507/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,6) true (345097763961/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 6 false
              [(-1,[7]), (1,[2, 7]), (1,[3, 6]), (-1,[2, 3])] ((-345097763961/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (149738081/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-149738081/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,9) false (5437679/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 true
              [(-1,[1, 13]), (-1,[5, 12]), (1,[1, 5])] ((-5437679/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,9) true (552200876301/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-552200876301/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,6) true (8467503/39375625) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 6 false
              [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((-8467503/39375625))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,1) true (336982861277/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-336982861277/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (11639528057/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-11639528057/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,3,6) true (24662218653/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 6 false
              [(-1,[2, 7]), (1,[1, 7])] ((-24662218653/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,1,6) false (10105197671/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 6 true
              [(-1,[5, 6]), (1,[0, 6])] ((-10105197671/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,1) true (233371/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 false
              [(-1,[5]), (1,[0])] ((-233371/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,4,5) true (12526359751/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-12526359751/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,6) true (175651326449/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
              [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-175651326449/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (328507/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-328507/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (52916795858273/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-52916795858273/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,9) true (5437679/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 false
              [(-1,[1, 13]), (1,[0, 1]), (-1,[0, 12])] ((-5437679/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,8) true (3144361/31375000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 false
              [(-1,[1, 11]), (1,[0, 1]), (-1,[0, 10])] ((-3144361/31375000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (5966112967/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-5966112967/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,4) true (11311885709/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-11311885709/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (0,5,1) 6
def clause : Clause := [[(1,[15]), (-1,[56]), (-1,[156]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨0,4,5,1,6⟩
def clause : Clause := [[(-1,[45, 16]), (-1,[14, 56]), (1,[46, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨2,4,1,6,9⟩
def clause : Clause := [[(-1,[124, 269]), (-1,[246, 129]), (1,[249, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,3,5,6,9⟩
def clause : Clause := [[(-1,[135, 169]), (-1,[136, 159]), (1,[139, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 0 4 3 1 6 9
def clause : Clause := [[(-1,[136, 49]), (-1,[169, 34]), (1,[369, 14]), (-1,[139, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 0 5 2 3 6 9
def clause : Clause := [[(1,[236, 59]), (-1,[369, 25]), (-1,[269, 35]), (-1,[239, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 0 5 3 1 6 9
def clause : Clause := [[(-1,[136, 59]), (-1,[169, 35]), (1,[369, 15]), (-1,[139, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 2 3 5 1 7 8
def clause : Clause := [[(-1,[157, 238]), (-1,[178, 235]), (-1,[578, 123]), (1,[158, 237])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 2 4 3 5 7 9
def clause : Clause := [[(-1,[357, 249]), (1,[579, 234]), (-1,[379, 245]), (-1,[359, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 2 4 3 1 7 8
def clause : Clause := [[(1,[137, 248]), (-1,[178, 234]), (-1,[378, 124]), (-1,[138, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 2 9 0 3 5 6
def clause : Clause := [[(-1,[35, 269]), (-1,[356, 29]), (-1,[56, 239]), (1,[36, 259])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 9 3 4 1 6
def clause : Clause := [[(-1,[134, 269]), (1,[146, 239]), (-1,[136, 249]), (-1,[346, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 5 2 4 1 7
def clause : Clause := [[(-1,[124, 357]), (1,[147, 235]), (-1,[127, 345]), (-1,[247, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 5 2 4 7 9
def clause : Clause := [[(-1,[247, 359]), (1,[479, 235]), (-1,[279, 345]), (-1,[249, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 1 0 2 5 6
def clause : Clause := [[(-1,[25, 136]), (1,[256, 13]), (-1,[56, 123]), (-1,[26, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 1 2 4 5 7
def clause : Clause := [[(-1,[245, 137]), (-1,[457, 123]), (1,[257, 134]), (-1,[247, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 1 2 4 6 9
def clause : Clause := [[(-1,[246, 139]), (1,[469, 123]), (-1,[269, 134]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (1,[569, 123]), (-1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 7 8 0 3 5 1
def clause : Clause := [[(-1,[35, 178]), (1,[135, 78]), (-1,[15, 378]), (-1,[13, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (2,3,4,7)
def clause : Clause := [[(1,[234]), (-1,[247]), (-1,[237]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.supportPent (2,3,8,7,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C33

namespace C34
def rel : Relation := Relation.fan (0,5,9) 6
def clause : Clause := [[(1,[59]), (-1,[56]), (-1,[569]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.fan (2,3,4) 7
def clause : Clause := [[(1,[234]), (-1,[237]), (-1,[347]), (-1,[247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [[(1,[259]), (-1,[256]), (-1,[569]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (2,7,9) 6
def clause : Clause := [[(1,[279]), (-1,[267]), (-1,[679]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (3,5,6) 7
def clause : Clause := [[(1,[356]), (-1,[357]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.plucker ⟨0,3,5,1,6⟩
def clause : Clause := [[(-1,[35, 16]), (-1,[13, 56]), (1,[36, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 2 9 3 5 1 6
def clause : Clause := [[(-1,[135, 269]), (1,[156, 239]), (-1,[136, 259]), (-1,[356, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 3 1 0 2 6 9
def clause : Clause := [[(-1,[26, 139]), (-1,[269, 13]), (1,[69, 123]), (-1,[29, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 7 8 2 3 4 1
def clause : Clause := [[(-1,[234, 178]), (1,[134, 278]), (-1,[124, 378]), (-1,[123, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (0,5,1,6)
def clause : Clause := [[(1,[15]), (-1,[16]), (-1,[56]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (0,5,6,9)
def clause : Clause := [[(-1,[56]), (-1,[69]), (1,[59]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C47

namespace C48
def rel : Relation := Relation.fan (2,4,8) 7
def clause : Clause := [[(1,[248]), (-1,[247]), (-1,[478]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.six 2 4 3 5 7 8
def clause : Clause := [[(-1,[357, 248]), (1,[578, 234]), (-1,[378, 245]), (-1,[358, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (3,4,6) 7
def clause : Clause := [[(1,[346]), (-1,[347]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (4,6,8) 7
def clause : Clause := [[(1,[468]), (-1,[467]), (-1,[678]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,8,7,1) true (by decide +kernel) (by decide +kernel),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    signed_clause hs C47.terms (by simpa [C47.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [75, 68, 41], ⟨13, true, (369703/1000000)⟩⟩, ⟨.polynomial 1, [72, 67, 34], ⟨49, true, (391203/1000000)⟩⟩, ⟨.polynomial 2, [72, 70, 33], ⟨15, true, (369703/1000000)⟩⟩, ⟨.polynomial 3, [66, 59, 44], ⟨123, true, (309311/1000000)⟩⟩, ⟨.polynomial 4, [67, 56, 44], ⟨239, true, (309311/1000000)⟩⟩, ⟨.polynomial 5, [48, 43, 32], ⟨359, true, (30219/100000)⟩⟩, ⟨.polynomial 6, [79, 74, 78, 76, 25], ⟨46, true, (24053/250000)⟩⟩, ⟨.polynomial 7, [67, 59, 66, 61, 18], ⟨126, true, (49043/500000)⟩⟩]
def state0 : List Endpoint := [⟨126, true, (49043/500000)⟩, ⟨46, true, (24053/250000)⟩, ⟨359, true, (30219/100000)⟩, ⟨239, true, (309311/1000000)⟩, ⟨123, true, (309311/1000000)⟩, ⟨15, true, (369703/1000000)⟩, ⟨49, true, (391203/1000000)⟩, ⟨13, true, (369703/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [4, 54, 70, 57, 25], ⟨138, true, (3989/31250)⟩⟩, ⟨.polynomial 9, [54, 34, 50, 38, 11], ⟨139, true, (167159/1000000)⟩⟩, ⟨.polynomial 10, [51, 8, 35, 87, 0, 3, 30], ⟨369, true, (15219/125000)⟩⟩, ⟨.polynomial 11, [0, 94, 63, 87, 6, 81, 29], ⟨236, true, (34221/200000)⟩⟩, ⟨.polynomial 12, [53, 81, 37, 88, 2, 82, 31], ⟨369, true, (155449/1000000)⟩⟩, ⟨.polynomial 13, [43, 75, 37, 77, 41, 9, 14], ⟨237, true, (49389/500000)⟩⟩, ⟨.polynomial 14, [57, 71, 52, 75, 8, 72, 31], ⟨579, true, (73213/500000)⟩⟩, ⟨.polynomial 15, [39, 80, 54, 75, 6, 73, 27], ⟨137, true, (15227/100000)⟩⟩]
def state1 : List Endpoint := [⟨137, true, (15227/100000)⟩, ⟨579, true, (73213/500000)⟩, ⟨237, true, (49389/500000)⟩, ⟨369, true, (155449/1000000)⟩, ⟨236, true, (34221/200000)⟩, ⟨369, true, (15219/125000)⟩, ⟨139, true, (167159/1000000)⟩, ⟨138, true, (3989/31250)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [92, 68, 60, 94, 86, 11, 37], ⟨259, true, (60349/200000)⟩⟩, ⟨.polynomial 17, [66, 69, 58, 74, 65, 71, 31], ⟨146, true, (7661/40000)⟩⟩, ⟨.polynomial 18, [78, 61, 73, 68, 76, 63, 34], ⟨147, true, (52537/250000)⟩⟩, ⟨.polynomial 19, [77, 13, 70, 69, 76, 62, 35], ⟨479, true, (30257/200000)⟩⟩, ⟨.polynomial 20, [103, 61, 90, 16, 101, 65, 42], ⟨256, true, (81427/500000)⟩⟩, ⟨.polynomial 21, [82, 5, 57, 17, 79, 66, 28], ⟨257, true, (134627/1000000)⟩⟩, ⟨.polynomial 22, [81, 12, 74, 71, 79, 63, 37], ⟨469, true, (216339/1000000)⟩⟩, ⟨.polynomial 23, [2, 13, 75, 68, 6, 64, 38], ⟨569, true, (88173/500000)⟩⟩]
def state2 : List Endpoint := [⟨569, true, (88173/500000)⟩, ⟨469, true, (216339/1000000)⟩, ⟨257, true, (134627/1000000)⟩, ⟨256, true, (81427/500000)⟩, ⟨479, true, (30257/200000)⟩, ⟨147, true, (52537/250000)⟩, ⟨146, true, (7661/40000)⟩, ⟨259, true, (60349/200000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [100, 48, 21, 63, 23, 52, 29], ⟨78, true, (74083/500000)⟩⟩, ⟨.polynomial 25, [11, 83, 72], ⟨234, true, (142389/500000)⟩⟩, ⟨.polynomial 26, [12, 4, 69], ⟨235, true, (65281/200000)⟩⟩, ⟨.polynomial 27, [15, 19, 68], ⟨123, true, (362191/1000000)⟩⟩, ⟨.polynomial 28, [16, 80, 15], ⟨239, true, (209777/500000)⟩⟩, ⟨.polynomial 29, [8, 81, 5], ⟨259, true, (2161/5000)⟩⟩, ⟨.polynomial 30, [22, 83, 56], ⟨127, true, (142043/500000)⟩⟩, ⟨.polynomial 31, [74, 69, 16], ⟨359, true, (166213/500000)⟩⟩]
def state3 : List Endpoint := [⟨359, true, (166213/500000)⟩, ⟨127, true, (142043/500000)⟩, ⟨259, true, (2161/5000)⟩, ⟨239, true, (209777/500000)⟩, ⟨123, true, (362191/1000000)⟩, ⟨235, true, (65281/200000)⟩, ⟨234, true, (142389/500000)⟩, ⟨78, true, (74083/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [13, 64, 56], ⟨148, true, (99037/250000)⟩⟩, ⟨.polynomial 33, [5, 41], ⟨237, true, (66581/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [56, 75, 102, 109, 107, 84, 71], ⟨456, true, (134119/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [57, 76, 103, 110, 10, 74, 59], ⟨678, true, (100773/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [55, 67, 104, 106, 120, 97, 96], ⟨246, true, (50003/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [56, 68, 105, 107, 117, 15, 6], ⟨267, true, (126299/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,3, false⟩, [56, 14, 104, 108, 123, 11, 9], ⟨236, true, (2686/15625)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [56, 86, 97, 5, 122, 115, 112], ⟨57, true, (32149/125000)⟩⟩]
def state4 : List Endpoint := [⟨57, true, (32149/125000)⟩, ⟨236, true, (2686/15625)⟩, ⟨267, true, (126299/1000000)⟩, ⟨246, true, (50003/200000)⟩, ⟨678, true, (100773/1000000)⟩, ⟨456, true, (134119/1000000)⟩, ⟨237, true, (66581/500000)⟩, ⟨148, true, (99037/250000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨57, true, (32149/125000)⟩, ⟨236, true, (2686/15625)⟩, ⟨267, true, (126299/1000000)⟩, ⟨246, true, (50003/200000)⟩, ⟨678, true, (100773/1000000)⟩, ⟨456, true, (134119/1000000)⟩, ⟨237, true, (66581/500000)⟩, ⟨148, true, (99037/250000)⟩, ⟨359, true, (166213/500000)⟩, ⟨259, true, (2161/5000)⟩, ⟨123, true, (362191/1000000)⟩, ⟨234, true, (142389/500000)⟩, ⟨469, true, (216339/1000000)⟩, ⟨257, true, (134627/1000000)⟩, ⟨256, true, (81427/500000)⟩, ⟨479, true, (30257/200000)⟩, ⟨147, true, (52537/250000)⟩, ⟨146, true, (7661/40000)⟩, ⟨137, true, (15227/100000)⟩, ⟨369, true, (155449/1000000)⟩, ⟨139, true, (167159/1000000)⟩, ⟨138, true, (3989/31250)⟩, ⟨126, true, (49043/500000)⟩, ⟨568, false, (8150874617/12600200000)⟩, ⟨158, false, (50474640249/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25534387033/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (51361471943/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (5252882073/20000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (332739/1000000)⟩, ⟨135, true, (328507/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨346, true, (345097763961/1000000000000)⟩, ⟨134, true, (149738081/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (5437679/50200000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (336982861277/500000000000)⟩, ⟨245, true, (11639528057/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨14, true, (233371/500000)⟩, ⟨45, true, (12526359751/63001000000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (175651326449/1000000000000)⟩, ⟨35, true, (328507/500000)⟩, ⟨29, true, (5437679/50200000)⟩, ⟨28, true, (3144361/31375000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (11311885709/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 14, 17, 18, 19, 20, 21, 22, 24, 27, 30, 31, 32, 40, 41, 43, 44, 45, 46, 47, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 62, 63, 64, 65, 68, 69, 70, 74, 75, 76, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 98, 100, 101, 102, 106, 107, 110, 112, 113, 114, 115, 116, 118, 119, 121, 122, 123, 124, 125] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [38, 59, 66, 6, 14, 56, 5], ⟨567, true, (33231/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [39, 60, 67, 7, 10, 9, 49], ⟨579, true, (87267/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [39, 57, 15, 8, 67, 22, 48], ⟨179, true, (108151/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [39, 56, 25, 4, 12, 11, 49], ⟨569, true, (8819/50000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [40, 57, 26, 5, 67, 55, 1], ⟨679, true, (24631/200000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 3,5, true⟩, [40, 24, 69, 6, 42, 31], ⟨356, false, (659989/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [40, 23, 28, 9, 75, 64, 27], ⟨368, true, (102883/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [39, 19, 71, 10, 88, 80, 78], ⟨16, true, (26531/200000)⟩⟩]
def state5 : List Endpoint := [⟨16, true, (26531/200000)⟩, ⟨368, true, (102883/1000000)⟩, ⟨356, false, (659989/1000000)⟩, ⟨679, true, (24631/200000)⟩, ⟨569, true, (8819/50000)⟩, ⟨179, true, (108151/1000000)⟩, ⟨579, true, (87267/500000)⟩, ⟨567, true, (33231/200000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [40, 20, 72, 11, 75, 73], ⟨126, true, (12801/125000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [37, 24, 60, 68, 62, 26, 53], ⟨167, true, (104303/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [37, 57, 28, 65, 68, 59, 17], ⟨478, true, (25033/200000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [36, 54, 0, 27, 22, 21, 80], ⟨237, true, (20179/125000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,6, true⟩, [37, 55, 1, 28, 72, 65, 5], ⟨367, true, (63447/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,2, false⟩, [36, 17, 58, 12, 95, 93, 92], ⟨27, true, (109871/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [37, 18, 59, 13, 91, 90, 89], ⟨37, true, (38549/200000)⟩⟩, ⟨.polynomial 0, [91, 7, 68], ⟨13, true, (200653/500000)⟩⟩]
def state6 : List Endpoint := [⟨13, true, (200653/500000)⟩, ⟨37, true, (38549/200000)⟩, ⟨27, true, (109871/1000000)⟩, ⟨367, true, (63447/500000)⟩, ⟨237, true, (20179/125000)⟩, ⟨478, true, (25033/200000)⟩, ⟨167, true, (104303/1000000)⟩, ⟨126, true, (12801/125000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 34, [88, 86, 12], ⟨59, true, (18119/50000)⟩⟩, ⟨.polynomial 35, [5, 83, 76], ⟨234, true, (43429/125000)⟩⟩, ⟨.polynomial 3, [19, 9, 71], ⟨123, true, (22957/62500)⟩⟩, ⟨.polynomial 4, [20, 83, 38], ⟨239, true, (420353/1000000)⟩⟩, ⟨.polynomial 36, [23, 84, 32], ⟨249, true, (279677/500000)⟩⟩, ⟨.polynomial 37, [35, 85, 17], ⟨259, true, (216117/500000)⟩⟩, ⟨.polynomial 38, [13, 24, 12], ⟨127, true, (33301/100000)⟩⟩, ⟨.polynomial 39, [25, 87, 18], ⟨279, true, (171227/500000)⟩⟩]
def state7 : List Endpoint := [⟨279, true, (171227/500000)⟩, ⟨127, true, (33301/100000)⟩, ⟨259, true, (216117/500000)⟩, ⟨249, true, (279677/500000)⟩, ⟨239, true, (420353/1000000)⟩, ⟨123, true, (22957/62500)⟩, ⟨234, true, (43429/125000)⟩, ⟨59, true, (18119/50000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 40, [79, 11, 23], ⟨356, true, (386049/1000000)⟩⟩, ⟨.polynomial 5, [80, 76, 23], ⟨359, true, (180267/500000)⟩⟩, ⟨.polynomial 41, [103, 18, 10, 98, 66], ⟨36, true, (37721/200000)⟩⟩, ⟨.polynomial 8, [8, 85, 96, 88, 65], ⟨138, true, (135821/1000000)⟩⟩, ⟨.polynomial 11, [47, 110, 92, 105, 8, 100, 67], ⟨236, true, (98211/500000)⟩⟩, ⟨.polynomial 12, [82, 12, 73, 106, 49, 101, 69], ⟨369, true, (83599/500000)⟩⟩, ⟨.polynomial 15, [73, 12, 82, 97, 2, 96, 63], ⟨137, true, (32613/200000)⟩⟩, ⟨.polynomial 17, [92, 95, 84, 10, 91, 96, 66], ⟨146, true, (24051/125000)⟩⟩]
def state8 : List Endpoint := [⟨146, true, (24051/125000)⟩, ⟨137, true, (32613/200000)⟩, ⟨369, true, (83599/500000)⟩, ⟨236, true, (98211/500000)⟩, ⟨138, true, (135821/1000000)⟩, ⟨36, true, (37721/200000)⟩, ⟨359, true, (180267/500000)⟩, ⟨356, true, (386049/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨146, true, (24051/125000)⟩, ⟨137, true, (32613/200000)⟩, ⟨369, true, (83599/500000)⟩, ⟨236, true, (98211/500000)⟩, ⟨138, true, (135821/1000000)⟩, ⟨36, true, (37721/200000)⟩, ⟨359, true, (180267/500000)⟩, ⟨356, true, (386049/1000000)⟩, ⟨279, true, (171227/500000)⟩, ⟨127, true, (33301/100000)⟩, ⟨259, true, (216117/500000)⟩, ⟨249, true, (279677/500000)⟩, ⟨123, true, (22957/62500)⟩, ⟨234, true, (43429/125000)⟩, ⟨13, true, (200653/500000)⟩, ⟨37, true, (38549/200000)⟩, ⟨27, true, (109871/1000000)⟩, ⟨367, true, (63447/500000)⟩, ⟨237, true, (20179/125000)⟩, ⟨478, true, (25033/200000)⟩, ⟨126, true, (12801/125000)⟩, ⟨16, true, (26531/200000)⟩, ⟨356, false, (659989/1000000)⟩, ⟨57, true, (32149/125000)⟩, ⟨246, true, (50003/200000)⟩, ⟨456, true, (134119/1000000)⟩, ⟨139, true, (167159/1000000)⟩, ⟨568, false, (8150874617/12600200000)⟩, ⟨158, false, (50474640249/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (51361471943/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (5252882073/20000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (328507/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨346, true, (345097763961/1000000000000)⟩, ⟨134, true, (149738081/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (5437679/50200000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (336982861277/500000000000)⟩, ⟨245, true, (11639528057/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (12526359751/63001000000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (328507/500000)⟩, ⟨29, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (11311885709/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 17, 18, 19, 20, 21, 23, 24, 26, 32, 35, 37, 52, 55, 56, 57, 58, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 103, 104, 106, 107, 109, 110, 112, 113, 114, 115, 116] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 42, [59, 65, 56, 10, 7, 66, 38], ⟨156, true, (38013/200000)⟩⟩, ⟨.polynomial 18, [69, 59, 10, 65, 68, 60, 41], ⟨147, true, (219007/1000000)⟩⟩, ⟨.polynomial 20, [81, 58, 74, 14, 79, 61, 46], ⟨256, true, (171027/1000000)⟩⟩, ⟨.polynomial 43, [80, 29, 68, 17, 79, 59, 42], ⟨69, true, (47683/500000)⟩⟩, ⟨.polynomial 21, [73, 5, 57, 16, 71, 63, 36], ⟨257, true, (143057/1000000)⟩⟩, ⟨.polynomial 22, [29, 31, 70, 68, 16, 61, 44], ⟨469, true, (56551/250000)⟩⟩, ⟨.polynomial 23, [3, 32, 71, 65, 16, 62, 45], ⟨569, true, (49201/250000)⟩⟩, ⟨.polynomial 44, [20, 53, 75, 62, 19, 26, 39], ⟨278, true, (160827/1000000)⟩⟩]
def state9 : List Endpoint := [⟨278, true, (160827/1000000)⟩, ⟨569, true, (49201/250000)⟩, ⟨469, true, (56551/250000)⟩, ⟨257, true, (143057/1000000)⟩, ⟨69, true, (47683/500000)⟩, ⟨256, true, (171027/1000000)⟩, ⟨147, true, (219007/1000000)⟩, ⟨156, true, (38013/200000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 45, [80, 29, 7], ⟨15, true, (10393/25000)⟩⟩, ⟨.polynomial 46, [81, 5, 2], ⟨59, true, (38517/100000)⟩⟩, ⟨.polynomial 27, [13, 30, 66], ⟨123, true, (39183/100000)⟩⟩, ⟨.polynomial 28, [14, 76, 13], ⟨239, true, (22831/50000)⟩⟩, ⟨.polynomial 29, [9, 77, 5], ⟨259, true, (460831/1000000)⟩⟩, ⟨.polynomial 32, [11, 32, 59], ⟨148, true, (109293/250000)⟩⟩, ⟨.polynomial 47, [5], ⟨13, true, (10393/25000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [60, 73, 38, 30, 86, 41, 64], ⟨179, true, (2869/25000)⟩⟩]
def state10 : List Endpoint := [⟨179, true, (2869/25000)⟩, ⟨13, true, (10393/25000)⟩, ⟨148, true, (109293/250000)⟩, ⟨259, true, (460831/1000000)⟩, ⟨239, true, (22831/50000)⟩, ⟨123, true, (39183/100000)⟩, ⟨59, true, (38517/100000)⟩, ⟨15, true, (10393/25000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 5,1, false⟩, [60, 72, 37, 21, 7, 75], ⟨156, true, (47659/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 0,3, false⟩, [60, 0, 38, 89, 92, 2], ⟨36, true, (47659/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [61, 1, 39, 90, 98, 87, 86], ⟨246, true, (31283/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [62, 2, 40, 91, 35, 14, 28], ⟨267, true, (9249/62500)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [61, 81, 87, 38, 99, 95, 93], ⟨57, true, (64399/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [62, 82, 88, 39, 18, 28, 46], ⟨567, true, (174819/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [63, 83, 89, 40, 9, 28, 73], ⟨579, true, (18253/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [62, 79, 43, 26, 15, 78, 69], ⟨678, true, (102557/1000000)⟩⟩]
def state11 : List Endpoint := [⟨678, true, (102557/1000000)⟩, ⟨579, true, (18253/100000)⟩, ⟨567, true, (174819/1000000)⟩, ⟨57, true, (64399/250000)⟩, ⟨267, true, (9249/62500)⟩, ⟨246, true, (31283/125000)⟩, ⟨36, true, (47659/250000)⟩, ⟨156, true, (47659/250000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [63, 80, 44, 27, 32, 78, 8], ⟨679, true, (67313/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [63, 27, 90, 28, 103, 10, 96], ⟨16, true, (66429/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [63, 26, 46, 7, 96, 86, 30], ⟨368, true, (52613/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [62, 21, 92, 8, 95, 93], ⟨126, true, (102439/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [59, 78, 29, 86, 88, 80, 14], ⟨478, true, (64759/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,2, false⟩, [51, 7, 46, 87, 110, 108, 106], ⟨27, true, (55767/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [60, 7, 84, 88, 86, 13, 77], ⟨167, true, (52529/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [60, 77, 2, 29, 44, 20, 101], ⟨237, true, (10989/62500)⟩⟩]
def state12 : List Endpoint := [⟨237, true, (10989/62500)⟩, ⟨167, true, (52529/500000)⟩, ⟨27, true, (55767/500000)⟩, ⟨478, true, (64759/500000)⟩, ⟨126, true, (102439/1000000)⟩, ⟨368, true, (52613/500000)⟩, ⟨16, true, (66429/500000)⟩, ⟨679, true, (67313/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨237, true, (10989/62500)⟩, ⟨167, true, (52529/500000)⟩, ⟨27, true, (55767/500000)⟩, ⟨478, true, (64759/500000)⟩, ⟨126, true, (102439/1000000)⟩, ⟨368, true, (52613/500000)⟩, ⟨16, true, (66429/500000)⟩, ⟨679, true, (67313/500000)⟩, ⟨678, true, (102557/1000000)⟩, ⟨579, true, (18253/100000)⟩, ⟨567, true, (174819/1000000)⟩, ⟨57, true, (64399/250000)⟩, ⟨267, true, (9249/62500)⟩, ⟨246, true, (31283/125000)⟩, ⟨36, true, (47659/250000)⟩, ⟨259, true, (460831/1000000)⟩, ⟨239, true, (22831/50000)⟩, ⟨59, true, (38517/100000)⟩, ⟨278, true, (160827/1000000)⟩, ⟨469, true, (56551/250000)⟩, ⟨369, true, (83599/500000)⟩, ⟨236, true, (98211/500000)⟩, ⟨356, true, (386049/1000000)⟩, ⟨356, false, (659989/1000000)⟩, ⟨456, true, (134119/1000000)⟩, ⟨139, true, (167159/1000000)⟩, ⟨568, false, (8150874617/12600200000)⟩, ⟨158, false, (50474640249/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (51361471943/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (5252882073/20000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (328507/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨346, true, (345097763961/1000000000000)⟩, ⟨134, true, (149738081/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (5437679/50200000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (336982861277/500000000000)⟩, ⟨245, true, (11639528057/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (12526359751/63001000000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (328507/500000)⟩, ⟨29, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (11311885709/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 19, 20, 22, 24, 26, 34, 35, 39, 54, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [27, 45, 47, 49, 22, 55, 5], ⟨367, true, (5241/40000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [27, 9, 48, 11, 75, 15, 74], ⟨37, true, (39291/200000)⟩⟩, ⟨.polynomial 0, [16, 8, 57], ⟨13, true, (208247/500000)⟩⟩, ⟨.polynomial 35, [3, 69, 63], ⟨234, true, (11307/31250)⟩⟩, ⟨.polynomial 3, [25, 8, 59], ⟨123, true, (391861/1000000)⟩⟩, ⟨.polynomial 48, [71, 23, 8], ⟨248, true, (76669/200000)⟩⟩, ⟨.polynomial 36, [19, 70, 25], ⟨249, true, (142367/250000)⟩⟩, ⟨.polynomial 38, [11, 19, 8], ⟨127, true, (355481/1000000)⟩⟩]
def state13 : List Endpoint := [⟨127, true, (355481/1000000)⟩, ⟨249, true, (142367/250000)⟩, ⟨248, true, (76669/200000)⟩, ⟨123, true, (391861/1000000)⟩, ⟨234, true, (11307/31250)⟩, ⟨13, true, (208247/500000)⟩, ⟨37, true, (39291/200000)⟩, ⟨367, true, (5241/40000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 39, [20, 72, 15], ⟨279, true, (37561/100000)⟩⟩, ⟨.polynomial 40, [66, 8, 19], ⟨356, true, (99711/250000)⟩⟩, ⟨.polynomial 5, [67, 63, 19], ⟨359, true, (36853/100000)⟩⟩, ⟨.polynomial 8, [6, 70, 80, 73, 51], ⟨138, true, (1741/12500)⟩⟩, ⟨.polynomial 11, [32, 90, 76, 86, 28, 83, 53], ⟨236, true, (25613/125000)⟩⟩, ⟨.polynomial 12, [68, 30, 59, 87, 38, 84, 55], ⟨369, true, (17041/100000)⟩⟩, ⟨.polynomial 49, [71, 8, 68, 82, 70, 80, 54], ⟨578, true, (18631/200000)⟩⟩, ⟨.polynomial 15, [60, 11, 69, 82, 3, 81, 50], ⟨137, true, (8279/50000)⟩⟩]
def state14 : List Endpoint := [⟨137, true, (8279/50000)⟩, ⟨578, true, (18631/200000)⟩, ⟨369, true, (17041/100000)⟩, ⟨236, true, (25613/125000)⟩, ⟨138, true, (1741/12500)⟩, ⟨359, true, (36853/100000)⟩, ⟨356, true, (99711/250000)⟩, ⟨279, true, (37561/100000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 16, [90, 80, 6, 91, 87, 32, 48], ⟨36, true, (194917/1000000)⟩⟩, ⟨.polynomial 17, [79, 81, 72, 10, 78, 82, 54], ⟨146, true, (96829/500000)⟩⟩, ⟨.polynomial 42, [76, 82, 73, 33, 8, 83, 55], ⟨156, true, (97719/500000)⟩⟩, ⟨.polynomial 18, [86, 76, 11, 82, 85, 77, 58], ⟨147, true, (55673/250000)⟩⟩, ⟨.polynomial 20, [98, 75, 91, 15, 96, 78, 63], ⟨256, true, (87243/500000)⟩⟩, ⟨.polynomial 43, [97, 46, 85, 18, 96, 76, 59], ⟨69, true, (48753/500000)⟩⟩, ⟨.polynomial 21, [90, 6, 74, 17, 88, 80, 53], ⟨257, true, (9137/62500)⟩⟩, ⟨.polynomial 22, [36, 48, 87, 85, 16, 78, 61], ⟨469, true, (227693/1000000)⟩⟩]
def state15 : List Endpoint := [⟨469, true, (227693/1000000)⟩, ⟨257, true, (9137/62500)⟩, ⟨69, true, (48753/500000)⟩, ⟨256, true, (87243/500000)⟩, ⟨147, true, (55673/250000)⟩, ⟨156, true, (97719/500000)⟩, ⟨146, true, (96829/500000)⟩, ⟨36, true, (194917/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 23, [3, 49, 88, 82, 39, 79, 62], ⟨569, true, (20171/100000)⟩⟩, ⟨.polynomial 44, [21, 70, 92, 79, 20, 28, 56], ⟨278, true, (83903/500000)⟩⟩, ⟨.polynomial 45, [97, 32, 7], ⟨15, true, (26331/62500)⟩⟩, ⟨.polynomial 46, [98, 5, 2], ⟨59, true, (49027/125000)⟩⟩, ⟨.polynomial 27, [15, 32, 83], ⟨123, true, (400343/1000000)⟩⟩, ⟨.polynomial 28, [16, 93, 15], ⟨239, true, (234157/500000)⟩⟩, ⟨.polynomial 29, [9, 94, 5], ⟨259, true, (117299/250000)⟩⟩, ⟨.polynomial 32, [11, 34, 76], ⟨148, true, (44521/100000)⟩⟩]
def state16 : List Endpoint := [⟨148, true, (44521/100000)⟩, ⟨259, true, (117299/250000)⟩, ⟨239, true, (234157/500000)⟩, ⟨123, true, (400343/1000000)⟩, ⟨59, true, (49027/125000)⟩, ⟨15, true, (26331/62500)⟩, ⟨278, true, (83903/500000)⟩, ⟨569, true, (20171/100000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 47, [5], ⟨13, true, (26331/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [77, 90, 44, 31, 103, 58, 81], ⟨179, true, (57397/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [76, 15, 40, 105, 113, 102, 101], ⟨246, true, (125133/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,7, false⟩, [76, 10, 13, 106, 37, 12, 26], ⟨267, true, (30773/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [76, 96, 102, 36, 114, 110, 108], ⟨57, true, (128901/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [77, 97, 103, 37, 16, 27, 61], ⟨567, true, (177109/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [78, 98, 104, 38, 7, 27, 88], ⟨579, true, (36967/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [77, 94, 43, 26, 13, 93, 84], ⟨678, true, (103541/1000000)⟩⟩]
def state17 : List Endpoint := [⟨678, true, (103541/1000000)⟩, ⟨579, true, (36967/200000)⟩, ⟨567, true, (177109/1000000)⟩, ⟨57, true, (128901/500000)⟩, ⟨267, true, (30773/200000)⟩, ⟨246, true, (125133/500000)⟩, ⟨179, true, (57397/500000)⟩, ⟨13, true, (26331/62500)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨678, true, (103541/1000000)⟩, ⟨579, true, (36967/200000)⟩, ⟨567, true, (177109/1000000)⟩, ⟨57, true, (128901/500000)⟩, ⟨267, true, (30773/200000)⟩, ⟨246, true, (125133/500000)⟩, ⟨179, true, (57397/500000)⟩, ⟨13, true, (26331/62500)⟩, ⟨148, true, (44521/100000)⟩, ⟨259, true, (117299/250000)⟩, ⟨239, true, (234157/500000)⟩, ⟨123, true, (400343/1000000)⟩, ⟨59, true, (49027/125000)⟩, ⟨278, true, (83903/500000)⟩, ⟨469, true, (227693/1000000)⟩, ⟨256, true, (87243/500000)⟩, ⟨147, true, (55673/250000)⟩, ⟨156, true, (97719/500000)⟩, ⟨146, true, (96829/500000)⟩, ⟨36, true, (194917/1000000)⟩, ⟨137, true, (8279/50000)⟩, ⟨578, true, (18631/200000)⟩, ⟨369, true, (17041/100000)⟩, ⟨236, true, (25613/125000)⟩, ⟨138, true, (1741/12500)⟩, ⟨356, true, (99711/250000)⟩, ⟨279, true, (37561/100000)⟩, ⟨234, true, (11307/31250)⟩, ⟨367, true, (5241/40000)⟩, ⟨126, true, (102439/1000000)⟩, ⟨356, false, (659989/1000000)⟩, ⟨456, true, (134119/1000000)⟩, ⟨139, true, (167159/1000000)⟩, ⟨568, false, (8150874617/12600200000)⟩, ⟨158, false, (50474640249/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (51361471943/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (5252882073/20000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (328507/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (149738081/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (5437679/50200000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (336982861277/500000000000)⟩, ⟨245, true, (11639528057/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (12526359751/63001000000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (328507/500000)⟩, ⟨29, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (11311885709/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31, 36, 39, 44, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [45, 61, 29, 23, 26, 59, 6], ⟨679, true, (139589/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [45, 23, 70, 24, 83, 8, 76], ⟨16, true, (133547/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [45, 20, 31, 7, 76, 67, 26], ⟨368, true, (53107/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [43, 20, 32, 18, 74, 61, 19], ⟨467, true, (120757/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [41, 59, 24, 67, 69, 61, 12], ⟨478, true, (130371/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,2, false⟩, [35, 7, 33, 68, 90, 88, 86], ⟨27, true, (112137/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [42, 7, 65, 69, 67, 23, 59], ⟨167, true, (105651/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [42, 59, 2, 23, 34, 18, 81], ⟨237, true, (89707/500000)⟩⟩]
def state18 : List Endpoint := [⟨237, true, (89707/500000)⟩, ⟨167, true, (105651/1000000)⟩, ⟨27, true, (112137/1000000)⟩, ⟨478, true, (130371/1000000)⟩, ⟨467, true, (120757/1000000)⟩, ⟨368, true, (53107/500000)⟩, ⟨16, true, (133547/1000000)⟩, ⟨679, true, (139589/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [42, 60, 29, 63, 33, 69, 5], ⟨367, true, (66417/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [42, 9, 30, 11, 88, 28, 87], ⟨37, true, (197953/1000000)⟩⟩, ⟨.polynomial 0, [29, 8, 71], ⟨13, true, (52683/125000)⟩⟩, ⟨.polynomial 35, [3, 82, 77], ⟨234, true, (182707/500000)⟩⟩, ⟨.polynomial 48, [83, 25, 7], ⟨248, true, (391177/1000000)⟩⟩, ⟨.polynomial 36, [18, 82, 27], ⟨249, true, (570959/1000000)⟩⟩, ⟨.polynomial 38, [43, 18, 7], ⟨127, true, (72391/200000)⟩⟩, ⟨.polynomial 39, [19, 84, 14], ⟨279, true, (193227/500000)⟩⟩]
def state19 : List Endpoint := [⟨279, true, (193227/500000)⟩, ⟨127, true, (72391/200000)⟩, ⟨249, true, (570959/1000000)⟩, ⟨248, true, (391177/1000000)⟩, ⟨234, true, (182707/500000)⟩, ⟨13, true, (52683/125000)⟩, ⟨37, true, (197953/1000000)⟩, ⟨367, true, (66417/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 50, [82, 7, 12], ⟨346, true, (346591/1000000)⟩⟩, ⟨.polynomial 40, [80, 8, 19], ⟨356, true, (402943/1000000)⟩⟩, ⟨.polynomial 5, [81, 77, 19], ⟨359, true, (74167/200000)⟩⟩, ⟨.polynomial 8, [30, 84, 93, 86, 66], ⟨138, true, (5619/40000)⟩⟩, ⟨.polynomial 11, [42, 103, 89, 99, 30, 96, 68], ⟨236, true, (103737/500000)⟩⟩, ⟨.polynomial 12, [82, 33, 74, 100, 53, 97, 70], ⟨369, true, (85701/500000)⟩⟩, ⟨.polynomial 49, [85, 9, 82, 95, 84, 93, 69], ⟨578, true, (94259/1000000)⟩⟩, ⟨.polynomial 15, [75, 11, 83, 95, 3, 94, 65], ⟨137, true, (83127/500000)⟩⟩]
def state20 : List Endpoint := [⟨137, true, (83127/500000)⟩, ⟨578, true, (94259/1000000)⟩, ⟨369, true, (85701/500000)⟩, ⟨236, true, (103737/500000)⟩, ⟨138, true, (5619/40000)⟩, ⟨359, true, (74167/200000)⟩, ⟨356, true, (402943/1000000)⟩, ⟨346, true, (346591/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 16, [103, 93, 6, 104, 100, 34, 63], ⟨36, true, (196951/1000000)⟩⟩, ⟨.polynomial 17, [92, 94, 86, 11, 8, 95, 69], ⟨146, true, (194057/1000000)⟩⟩, ⟨.polynomial 42, [90, 95, 87, 35, 8, 96, 70], ⟨156, true, (9853/50000)⟩⟩, ⟨.polynomial 18, [99, 90, 12, 95, 98, 91, 73], ⟨147, true, (111877/500000)⟩⟩, ⟨.polynomial 20, [111, 89, 104, 39, 109, 92, 78], ⟨256, true, (175681/1000000)⟩⟩, ⟨.polynomial 43, [110, 61, 98, 18, 109, 90, 74], ⟨69, true, (98207/1000000)⟩⟩, ⟨.polynomial 21, [103, 6, 88, 41, 101, 94, 68], ⟨257, true, (73617/500000)⟩⟩, ⟨.polynomial 22, [36, 63, 100, 98, 17, 92, 76], ⟨469, true, (227903/1000000)⟩⟩]
def state21 : List Endpoint := [⟨469, true, (227903/1000000)⟩, ⟨257, true, (73617/500000)⟩, ⟨69, true, (98207/1000000)⟩, ⟨256, true, (175681/1000000)⟩, ⟨147, true, (111877/500000)⟩, ⟨156, true, (9853/50000)⟩, ⟨146, true, (194057/1000000)⟩, ⟨36, true, (196951/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨469, true, (227903/1000000)⟩, ⟨257, true, (73617/500000)⟩, ⟨69, true, (98207/1000000)⟩, ⟨256, true, (175681/1000000)⟩, ⟨147, true, (111877/500000)⟩, ⟨156, true, (9853/50000)⟩, ⟨146, true, (194057/1000000)⟩, ⟨36, true, (196951/1000000)⟩, ⟨137, true, (83127/500000)⟩, ⟨578, true, (94259/1000000)⟩, ⟨369, true, (85701/500000)⟩, ⟨236, true, (103737/500000)⟩, ⟨138, true, (5619/40000)⟩, ⟨359, true, (74167/200000)⟩, ⟨356, true, (402943/1000000)⟩, ⟨279, true, (193227/500000)⟩, ⟨234, true, (182707/500000)⟩, ⟨37, true, (197953/1000000)⟩, ⟨367, true, (66417/500000)⟩, ⟨237, true, (89707/500000)⟩, ⟨27, true, (112137/1000000)⟩, ⟨478, true, (130371/1000000)⟩, ⟨16, true, (133547/1000000)⟩, ⟨57, true, (128901/500000)⟩, ⟨259, true, (117299/250000)⟩, ⟨123, true, (400343/1000000)⟩, ⟨126, true, (102439/1000000)⟩, ⟨356, false, (659989/1000000)⟩, ⟨456, true, (134119/1000000)⟩, ⟨139, true, (167159/1000000)⟩, ⟨568, false, (8150874617/12600200000)⟩, ⟨158, false, (50474640249/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (51361471943/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (5252882073/20000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (328507/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (149738081/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (5437679/50200000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (336982861277/500000000000)⟩, ⟨245, true, (11639528057/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (12526359751/63001000000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (328507/500000)⟩, ⟨29, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (11311885709/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 20, 22, 23, 24, 26, 27, 30, 35, 41, 43, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 23, [3, 29, 66, 61, 24, 58, 42], ⟨569, true, (203191/1000000)⟩⟩, ⟨.polynomial 44, [17, 50, 70, 58, 26, 22, 36], ⟨278, true, (16983/100000)⟩⟩, ⟨.polynomial 45, [75, 24, 7], ⟨15, true, (423607/1000000)⟩⟩, ⟨.polynomial 46, [76, 5, 2], ⟨59, true, (197199/500000)⟩⟩, ⟨.polynomial 27, [15, 30, 62], ⟨123, true, (402913/1000000)⟩⟩, ⟨.polynomial 28, [16, 71, 15], ⟨239, true, (117969/250000)⟩⟩, ⟨.polynomial 29, [9, 72, 5], ⟨259, true, (7373/15625)⟩⟩, ⟨.polynomial 32, [11, 28, 56], ⟨148, true, (3577/8000)⟩⟩]
def state22 : List Endpoint := [⟨148, true, (3577/8000)⟩, ⟨259, true, (7373/15625)⟩, ⟨239, true, (117969/250000)⟩, ⟨123, true, (402913/1000000)⟩, ⟨59, true, (197199/500000)⟩, ⟨15, true, (423607/1000000)⟩, ⟨278, true, (16983/100000)⟩, ⟨569, true, (203191/1000000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 47, [5], ⟨13, true, (423607/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [57, 69, 32, 26, 81, 38, 60], ⟨179, true, (28703/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [56, 15, 32, 83, 91, 80, 79], ⟨246, true, (250271/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,7, false⟩, [56, 10, 13, 84, 31, 12, 26], ⟨267, true, (156013/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [56, 75, 80, 31, 92, 88, 86], ⟨57, true, (257853/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [57, 76, 81, 32, 16, 27, 41], ⟨567, true, (35571/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [58, 77, 82, 33, 7, 27, 67], ⟨579, true, (185537/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [57, 73, 41, 26, 13, 72, 64], ⟨678, true, (51913/500000)⟩⟩]
def state23 : List Endpoint := [⟨678, true, (51913/500000)⟩, ⟨579, true, (185537/1000000)⟩, ⟨567, true, (35571/200000)⟩, ⟨57, true, (257853/1000000)⟩, ⟨267, true, (156013/1000000)⟩, ⟨246, true, (250271/1000000)⟩, ⟨179, true, (28703/250000)⟩, ⟨13, true, (423607/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [58, 74, 42, 27, 31, 72, 6], ⟨679, true, (141207/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [58, 27, 83, 28, 96, 8, 89], ⟨16, true, (16729/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [58, 24, 44, 7, 89, 80, 30], ⟨368, true, (21311/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [57, 19, 85, 8, 88, 86], ⟨126, true, (2561/25000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [57, 25, 0, 23, 88, 75, 24], ⟨467, true, (15147/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [55, 73, 29, 81, 83, 75, 13], ⟨478, true, (65287/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,2, false⟩, [49, 8, 40, 82, 104, 102, 100], ⟨27, true, (112401/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [56, 8, 79, 83, 81, 28, 73], ⟨167, true, (26463/250000)⟩⟩]
def state24 : List Endpoint := [⟨167, true, (26463/250000)⟩, ⟨27, true, (112401/1000000)⟩, ⟨478, true, (65287/500000)⟩, ⟨467, true, (15147/125000)⟩, ⟨126, true, (2561/25000)⟩, ⟨368, true, (21311/200000)⟩, ⟨16, true, (16729/125000)⟩, ⟨679, true, (141207/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [56, 73, 2, 28, 40, 19, 95], ⟨237, true, (90193/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [56, 74, 34, 77, 39, 83, 6], ⟨367, true, (133421/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [56, 10, 35, 12, 102, 33, 101], ⟨37, true, (12417/62500)⟩⟩, ⟨.polynomial 0, [34, 9, 85], ⟨13, true, (423783/1000000)⟩⟩, ⟨.polynomial 35, [3, 96, 91], ⟨234, true, (183193/500000)⟩⟩, ⟨.polynomial 3, [40, 9, 87], ⟨123, true, (201457/500000)⟩⟩, ⟨.polynomial 48, [98, 28, 8], ⟨248, true, (98351/250000)⟩⟩, ⟨.polynomial 36, [20, 97, 31], ⟨249, true, (285587/500000)⟩⟩]
def state25 : List Endpoint := [⟨249, true, (285587/500000)⟩, ⟨248, true, (98351/250000)⟩, ⟨123, true, (201457/500000)⟩, ⟨234, true, (183193/500000)⟩, ⟨13, true, (423783/1000000)⟩, ⟨37, true, (12417/62500)⟩, ⟨367, true, (133421/1000000)⟩, ⟨237, true, (90193/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨249, true, (285587/500000)⟩, ⟨248, true, (98351/250000)⟩, ⟨123, true, (201457/500000)⟩, ⟨234, true, (183193/500000)⟩, ⟨13, true, (423783/1000000)⟩, ⟨37, true, (12417/62500)⟩, ⟨367, true, (133421/1000000)⟩, ⟨237, true, (90193/500000)⟩, ⟨167, true, (26463/250000)⟩, ⟨27, true, (112401/1000000)⟩, ⟨478, true, (65287/500000)⟩, ⟨467, true, (15147/125000)⟩, ⟨126, true, (2561/25000)⟩, ⟨16, true, (16729/125000)⟩, ⟨679, true, (141207/1000000)⟩, ⟨579, true, (185537/1000000)⟩, ⟨567, true, (35571/200000)⟩, ⟨57, true, (257853/1000000)⟩, ⟨267, true, (156013/1000000)⟩, ⟨246, true, (250271/1000000)⟩, ⟨259, true, (7373/15625)⟩, ⟨239, true, (117969/250000)⟩, ⟨59, true, (197199/500000)⟩, ⟨369, true, (85701/500000)⟩, ⟨356, false, (659989/1000000)⟩, ⟨456, true, (134119/1000000)⟩, ⟨139, true, (167159/1000000)⟩, ⟨568, false, (8150874617/12600200000)⟩, ⟨158, false, (50474640249/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (51361471943/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (5252882073/20000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (328507/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (149738081/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (5437679/50200000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (336982861277/500000000000)⟩, ⟨245, true, (11639528057/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (12526359751/63001000000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (328507/500000)⟩, ⟨29, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (11311885709/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 17, 18, 19, 20, 21, 25, 26, 28, 42, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 38, [12, 18, 8], ⟨127, true, (72861/200000)⟩⟩, ⟨.polynomial 39, [19, 63, 15], ⟨279, true, (19511/50000)⟩⟩, ⟨.polynomial 50, [61, 8, 13], ⟨346, true, (347597/1000000)⟩⟩, ⟨.polynomial 40, [59, 9, 19], ⟨356, true, (101069/250000)⟩⟩, ⟨.polynomial 5, [60, 56, 19], ⟨359, true, (371537/1000000)⟩⟩, ⟨.polynomial 8, [7, 63, 72, 65, 45], ⟨138, true, (70419/500000)⟩⟩, ⟨.polynomial 11, [29, 82, 68, 78, 27, 75, 47], ⟨236, true, (10413/50000)⟩⟩, ⟨.polynomial 12, [61, 29, 53, 79, 33, 76, 49], ⟨369, true, (17171/100000)⟩⟩]
def state26 : List Endpoint := [⟨369, true, (17171/100000)⟩, ⟨236, true, (10413/50000)⟩, ⟨138, true, (70419/500000)⟩, ⟨359, true, (371537/1000000)⟩, ⟨356, true, (101069/250000)⟩, ⟨346, true, (347597/1000000)⟩, ⟨279, true, (19511/50000)⟩, ⟨127, true, (72861/200000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 49, [64, 9, 61, 74, 63, 72, 48], ⟨578, true, (94573/1000000)⟩⟩, ⟨.polynomial 15, [54, 12, 62, 74, 3, 73, 44], ⟨137, true, (166443/1000000)⟩⟩, ⟨.polynomial 16, [82, 72, 6, 83, 79, 31, 43], ⟨36, true, (197583/1000000)⟩⟩, ⟨.polynomial 17, [71, 73, 65, 11, 8, 74, 48], ⟨146, true, (48557/250000)⟩⟩, ⟨.polynomial 42, [69, 74, 66, 32, 8, 75, 49], ⟨156, true, (197583/1000000)⟩⟩, ⟨.polynomial 18, [78, 69, 12, 74, 77, 70, 52], ⟨147, true, (11207/50000)⟩⟩, ⟨.polynomial 20, [90, 68, 83, 16, 88, 71, 57], ⟨256, true, (44011/250000)⟩⟩, ⟨.polynomial 43, [89, 41, 77, 19, 88, 69, 53], ⟨69, true, (98533/1000000)⟩⟩]
def state27 : List Endpoint := [⟨69, true, (98533/1000000)⟩, ⟨256, true, (44011/250000)⟩, ⟨147, true, (11207/50000)⟩, ⟨156, true, (197583/1000000)⟩, ⟨146, true, (48557/250000)⟩, ⟨36, true, (197583/1000000)⟩, ⟨137, true, (166443/1000000)⟩, ⟨578, true, (94573/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 21, [82, 6, 67, 18, 80, 73, 48], ⟨257, true, (73773/500000)⟩⟩, ⟨.polynomial 22, [36, 43, 79, 77, 17, 71, 55], ⟨469, true, (45587/200000)⟩⟩, ⟨.polynomial 23, [3, 44, 80, 75, 38, 72, 56], ⟨569, true, (10183/50000)⟩⟩, ⟨.polynomial 44, [22, 64, 84, 72, 21, 29, 51], ⟨278, true, (170409/1000000)⟩⟩, ⟨.polynomial 51, [9, 33, 74], ⟨13, true, (84883/200000)⟩⟩, ⟨.polynomial 46, [90, 5, 2], ⟨59, true, (395193/1000000)⟩⟩, ⟨.polynomial 27, [15, 34, 76], ⟨123, true, (4037/10000)⟩⟩, ⟨.polynomial 28, [16, 85, 15], ⟨239, true, (47297/100000)⟩⟩]
def state28 : List Endpoint := [⟨239, true, (47297/100000)⟩, ⟨123, true, (4037/10000)⟩, ⟨59, true, (395193/1000000)⟩, ⟨13, true, (84883/200000)⟩, ⟨278, true, (170409/1000000)⟩, ⟨569, true, (10183/50000)⟩, ⟨469, true, (45587/200000)⟩, ⟨257, true, (73773/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 29, [9, 86, 5], ⟨259, true, (7386/15625)⟩⟩, ⟨.polynomial 32, [11, 35, 70], ⟨148, true, (223857/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [70, 82, 43, 31, 94, 52, 73], ⟨179, true, (1794/15625)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [69, 14, 40, 96, 104, 93, 92], ⟨246, true, (125137/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,7, false⟩, [69, 9, 12, 97, 37, 11, 26], ⟨267, true, (31359/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [69, 88, 93, 36, 105, 101, 99], ⟨57, true, (257867/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [70, 89, 94, 37, 15, 26, 55], ⟨567, true, (89047/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [71, 90, 95, 38, 6, 26, 80], ⟨579, true, (185753/1000000)⟩⟩]
def state29 : List Endpoint := [⟨579, true, (185753/1000000)⟩, ⟨567, true, (89047/500000)⟩, ⟨57, true, (257867/1000000)⟩, ⟨267, true, (31359/200000)⟩, ⟨246, true, (125137/500000)⟩, ⟨179, true, (1794/15625)⟩, ⟨148, true, (223857/500000)⟩, ⟨259, true, (7386/15625)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [70, 86, 44, 25, 12, 85, 77], ⟨678, true, (103907/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [71, 87, 45, 26, 31, 85, 6], ⟨679, true, (28353/200000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [71, 26, 96, 27, 109, 13, 102], ⟨16, true, (33483/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [71, 23, 47, 7, 102, 93, 29], ⟨368, true, (106659/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [70, 23, 48, 21, 100, 87, 22], ⟨467, true, (60659/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [68, 85, 27, 93, 95, 87, 11], ⟨478, true, (32659/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,2, false⟩, [62, 7, 44, 94, 116, 114, 112], ⟨27, true, (112487/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [69, 7, 91, 95, 93, 26, 85], ⟨167, true, (26479/250000)⟩⟩]
def state30 : List Endpoint := [⟨167, true, (26479/250000)⟩, ⟨27, true, (112487/1000000)⟩, ⟨478, true, (32659/250000)⟩, ⟨467, true, (60659/500000)⟩, ⟨368, true, (106659/1000000)⟩, ⟨16, true, (33483/250000)⟩, ⟨679, true, (28353/200000)⟩, ⟨678, true, (103907/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨167, true, (26479/250000)⟩, ⟨27, true, (112487/1000000)⟩, ⟨478, true, (32659/250000)⟩, ⟨467, true, (60659/500000)⟩, ⟨368, true, (106659/1000000)⟩, ⟨16, true, (33483/250000)⟩, ⟨679, true, (28353/200000)⟩, ⟨678, true, (103907/1000000)⟩, ⟨579, true, (185753/1000000)⟩, ⟨567, true, (89047/500000)⟩, ⟨57, true, (257867/1000000)⟩, ⟨267, true, (31359/200000)⟩, ⟨246, true, (125137/500000)⟩, ⟨259, true, (7386/15625)⟩, ⟨239, true, (47297/100000)⟩, ⟨123, true, (4037/10000)⟩, ⟨59, true, (395193/1000000)⟩, ⟨278, true, (170409/1000000)⟩, ⟨469, true, (45587/200000)⟩, ⟨147, true, (11207/50000)⟩, ⟨36, true, (197583/1000000)⟩, ⟨578, true, (94573/1000000)⟩, ⟨369, true, (17171/100000)⟩, ⟨356, true, (101069/250000)⟩, ⟨234, true, (183193/500000)⟩, ⟨126, true, (2561/25000)⟩, ⟨356, false, (659989/1000000)⟩, ⟨456, true, (134119/1000000)⟩, ⟨139, true, (167159/1000000)⟩, ⟨568, false, (8150874617/12600200000)⟩, ⟨158, false, (50474640249/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (51361471943/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (5252882073/20000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (328507/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (149738081/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (5437679/50200000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (336982861277/500000000000)⟩, ⟨245, true, (11639528057/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (12526359751/63001000000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (328507/500000)⟩, ⟨29, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (11311885709/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 20, 22, 26, 29, 31, 32, 36, 43, 52, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [31, 47, 2, 19, 24, 15, 69], ⟨237, true, (45167/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [31, 48, 22, 51, 24, 57, 5], ⟨367, true, (13361/100000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [31, 9, 23, 11, 76, 22, 75], ⟨37, true, (39777/200000)⟩⟩, ⟨.polynomial 0, [23, 8, 59], ⟨13, true, (84903/200000)⟩⟩, ⟨.polynomial 35, [3, 70, 65], ⟨234, true, (91667/250000)⟩⟩, ⟨.polynomial 48, [71, 22, 7], ⟨248, true, (78809/200000)⟩⟩, ⟨.polynomial 36, [18, 70, 24], ⟨249, true, (571209/1000000)⟩⟩, ⟨.polynomial 38, [32, 18, 7], ⟨127, true, (365151/1000000)⟩⟩]
def state31 : List Endpoint := [⟨127, true, (365151/1000000)⟩, ⟨249, true, (571209/1000000)⟩, ⟨248, true, (78809/200000)⟩, ⟨234, true, (91667/250000)⟩, ⟨13, true, (84903/200000)⟩, ⟨37, true, (39777/200000)⟩, ⟨367, true, (13361/100000)⟩, ⟨237, true, (45167/250000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 39, [19, 72, 14], ⟨279, true, (9789/25000)⟩⟩, ⟨.polynomial 50, [70, 7, 12], ⟨346, true, (43491/125000)⟩⟩, ⟨.polynomial 40, [68, 8, 19], ⟨356, true, (12647/31250)⟩⟩, ⟨.polynomial 5, [69, 65, 19], ⟨359, true, (371753/1000000)⟩⟩, ⟨.polynomial 8, [27, 72, 81, 74, 54], ⟨138, true, (35237/250000)⟩⟩, ⟨.polynomial 11, [35, 91, 77, 87, 27, 84, 56], ⟨236, true, (208503/1000000)⟩⟩, ⟨.polynomial 12, [70, 30, 62, 88, 42, 85, 58], ⟨369, true, (85911/500000)⟩⟩, ⟨.polynomial 49, [73, 9, 70, 83, 72, 81, 57], ⟨578, true, (94663/1000000)⟩⟩]
def state32 : List Endpoint := [⟨578, true, (94663/1000000)⟩, ⟨369, true, (85911/500000)⟩, ⟨236, true, (208503/1000000)⟩, ⟨138, true, (35237/250000)⟩, ⟨359, true, (371753/1000000)⟩, ⟨356, true, (12647/31250)⟩, ⟨346, true, (43491/125000)⟩, ⟨279, true, (9789/25000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 15, [63, 11, 71, 83, 3, 82, 53], ⟨137, true, (83249/500000)⟩⟩, ⟨.polynomial 16, [91, 81, 6, 92, 88, 31, 52], ⟨36, true, (9889/50000)⟩⟩, ⟨.polynomial 17, [80, 82, 74, 11, 8, 83, 57], ⟨146, true, (4857/25000)⟩⟩, ⟨.polynomial 42, [78, 83, 75, 32, 8, 84, 58], ⟨156, true, (197747/1000000)⟩⟩, ⟨.polynomial 18, [87, 78, 12, 83, 86, 79, 61], ⟨147, true, (224279/1000000)⟩⟩, ⟨.polynomial 20, [99, 77, 92, 36, 97, 80, 66], ⟨256, true, (88077/500000)⟩⟩, ⟨.polynomial 43, [98, 50, 86, 18, 97, 78, 62], ⟨69, true, (98637/1000000)⟩⟩, ⟨.polynomial 21, [91, 6, 76, 38, 89, 82, 57], ⟨257, true, (147641/1000000)⟩⟩]
def state33 : List Endpoint := [⟨257, true, (147641/1000000)⟩, ⟨69, true, (98637/1000000)⟩, ⟨256, true, (88077/500000)⟩, ⟨147, true, (224279/1000000)⟩, ⟨156, true, (197747/1000000)⟩, ⟨146, true, (4857/25000)⟩, ⟨36, true, (9889/50000)⟩, ⟨137, true, (83249/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 22, [36, 52, 88, 86, 17, 80, 64], ⟨469, true, (11397/50000)⟩⟩, ⟨.polynomial 23, [3, 53, 89, 84, 38, 81, 65], ⟨569, true, (40761/200000)⟩⟩, ⟨.polynomial 44, [21, 73, 93, 81, 41, 28, 60], ⟨278, true, (21323/125000)⟩⟩, ⟨.polynomial 51, [9, 32, 83], ⟨13, true, (53089/125000)⟩⟩, ⟨.polynomial 46, [99, 5, 2], ⟨59, true, (197721/500000)⟩⟩, ⟨.polynomial 27, [15, 54, 85], ⟨123, true, (403943/1000000)⟩⟩, ⟨.polynomial 28, [16, 94, 15], ⟨239, true, (18933/40000)⟩⟩, ⟨.polynomial 52, [43, 95, 6], ⟨249, true, (285607/500000)⟩⟩]
def state34 : List Endpoint := [⟨249, true, (285607/500000)⟩, ⟨239, true, (18933/40000)⟩, ⟨123, true, (403943/1000000)⟩, ⟨59, true, (197721/500000)⟩, ⟨13, true, (53089/125000)⟩, ⟨278, true, (21323/125000)⟩, ⟨569, true, (40761/200000)⟩, ⟨469, true, (11397/50000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 29, [10, 96, 6], ⟨259, true, (472959/1000000)⟩⟩, ⟨.polynomial 32, [12, 35, 80], ⟨148, true, (89583/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [80, 92, 44, 31, 104, 62, 83], ⟨179, true, (114817/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,7, false⟩, [78, 9, 12, 106, 36, 11, 26], ⟨267, true, (31413/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [78, 97, 102, 35, 114, 110, 108], ⟨57, true, (257871/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [79, 98, 103, 36, 15, 26, 64], ⟨567, true, (17817/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [80, 99, 104, 37, 5, 26, 89], ⟨579, true, (185819/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [79, 95, 64, 25, 12, 94, 86], ⟨678, true, (25983/250000)⟩⟩]
def state35 : List Endpoint := [⟨678, true, (25983/250000)⟩, ⟨579, true, (185819/1000000)⟩, ⟨567, true, (17817/100000)⟩, ⟨57, true, (257871/1000000)⟩, ⟨267, true, (31413/200000)⟩, ⟨179, true, (114817/1000000)⟩, ⟨148, true, (89583/200000)⟩, ⟨259, true, (472959/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨678, true, (25983/250000)⟩, ⟨579, true, (185819/1000000)⟩, ⟨567, true, (17817/100000)⟩, ⟨57, true, (257871/1000000)⟩, ⟨267, true, (31413/200000)⟩, ⟨179, true, (114817/1000000)⟩, ⟨148, true, (89583/200000)⟩, ⟨259, true, (472959/1000000)⟩, ⟨249, true, (285607/500000)⟩, ⟨239, true, (18933/40000)⟩, ⟨123, true, (403943/1000000)⟩, ⟨59, true, (197721/500000)⟩, ⟨13, true, (53089/125000)⟩, ⟨278, true, (21323/125000)⟩, ⟨256, true, (88077/500000)⟩, ⟨147, true, (224279/1000000)⟩, ⟨156, true, (197747/1000000)⟩, ⟨146, true, (4857/25000)⟩, ⟨36, true, (9889/50000)⟩, ⟨137, true, (83249/500000)⟩, ⟨578, true, (94663/1000000)⟩, ⟨369, true, (85911/500000)⟩, ⟨236, true, (208503/1000000)⟩, ⟨138, true, (35237/250000)⟩, ⟨356, true, (12647/31250)⟩, ⟨279, true, (9789/25000)⟩, ⟨234, true, (91667/250000)⟩, ⟨367, true, (13361/100000)⟩, ⟨246, true, (125137/500000)⟩, ⟨126, true, (2561/25000)⟩, ⟨356, false, (659989/1000000)⟩, ⟨456, true, (134119/1000000)⟩, ⟨139, true, (167159/1000000)⟩, ⟨568, false, (8150874617/12600200000)⟩, ⟨158, false, (50474640249/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (51361471943/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (5252882073/20000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (328507/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (149738081/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (5437679/50200000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (336982861277/500000000000)⟩, ⟨245, true, (11639528057/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (328507/500000)⟩, ⟨29, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (11311885709/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 31, 35, 38, 52, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 113, 114, 115, 116, 117, 118, 119, 120] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [44, 60, 29, 22, 25, 58, 5], ⟨679, true, (70981/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [44, 22, 69, 23, 81, 13, 75], ⟨16, true, (133969/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [44, 19, 31, 30, 75, 66, 25], ⟨368, true, (106691/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [43, 19, 32, 17, 73, 60, 18], ⟨467, true, (24273/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [41, 58, 23, 66, 68, 60, 10], ⟨478, true, (65329/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,2, false⟩, [35, 7, 32, 67, 88, 86, 84], ⟨27, true, (56257/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [42, 7, 64, 68, 66, 22, 58], ⟨167, true, (105937/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [42, 58, 2, 22, 33, 17, 80], ⟨237, true, (90377/500000)⟩⟩]
def state36 : List Endpoint := [⟨237, true, (90377/500000)⟩, ⟨167, true, (105937/1000000)⟩, ⟨27, true, (56257/500000)⟩, ⟨478, true, (65329/500000)⟩, ⟨467, true, (24273/200000)⟩, ⟨368, true, (106691/1000000)⟩, ⟨16, true, (133969/1000000)⟩, ⟨679, true, (70981/500000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [42, 59, 28, 62, 32, 68, 5], ⟨367, true, (13367/100000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [42, 9, 29, 11, 86, 27, 85], ⟨37, true, (3979/20000)⟩⟩, ⟨.polynomial 0, [28, 8, 70], ⟨13, true, (424749/1000000)⟩⟩, ⟨.polynomial 35, [3, 81, 76], ⟨234, true, (183377/500000)⟩⟩, ⟨.polynomial 48, [82, 25, 7], ⟨248, true, (197121/500000)⟩⟩, ⟨.polynomial 38, [42, 17, 6], ⟨127, true, (182721/500000)⟩⟩, ⟨.polynomial 39, [18, 82, 13], ⟨279, true, (392027/1000000)⟩⟩, ⟨.polynomial 50, [80, 6, 11], ⟨346, true, (69607/200000)⟩⟩]
def state37 : List Endpoint := [⟨346, true, (69607/200000)⟩, ⟨279, true, (392027/1000000)⟩, ⟨127, true, (182721/500000)⟩, ⟨248, true, (197121/500000)⟩, ⟨234, true, (183377/500000)⟩, ⟨13, true, (424749/1000000)⟩, ⟨37, true, (3979/20000)⟩, ⟨367, true, (13367/100000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 40, [78, 7, 18], ⟨356, true, (10121/25000)⟩⟩, ⟨.polynomial 5, [79, 75, 18], ⟨359, true, (371819/1000000)⟩⟩, ⟨.polynomial 8, [28, 82, 91, 84, 64], ⟨138, true, (140983/1000000)⟩⟩, ⟨.polynomial 11, [40, 100, 87, 96, 28, 94, 66], ⟨236, true, (41717/200000)⟩⟩, ⟨.polynomial 12, [80, 31, 72, 97, 52, 95, 68], ⟨369, true, (171857/1000000)⟩⟩, ⟨.polynomial 49, [83, 8, 80, 93, 82, 91, 67], ⟨578, true, (94691/1000000)⟩⟩, ⟨.polynomial 15, [73, 10, 81, 93, 3, 92, 63], ⟨137, true, (33303/200000)⟩⟩, ⟨.polynomial 16, [100, 91, 6, 101, 98, 32, 62], ⟨36, true, (197843/1000000)⟩⟩]
def state38 : List Endpoint := [⟨36, true, (197843/1000000)⟩, ⟨137, true, (33303/200000)⟩, ⟨578, true, (94691/1000000)⟩, ⟨369, true, (171857/1000000)⟩, ⟨236, true, (41717/200000)⟩, ⟨138, true, (140983/1000000)⟩, ⟨359, true, (371819/1000000)⟩, ⟨356, true, (10121/25000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨36, true, (197843/1000000)⟩, ⟨137, true, (33303/200000)⟩, ⟨578, true, (94691/1000000)⟩, ⟨369, true, (171857/1000000)⟩, ⟨236, true, (41717/200000)⟩, ⟨138, true, (140983/1000000)⟩, ⟨359, true, (371819/1000000)⟩, ⟨356, true, (10121/25000)⟩, ⟨346, true, (69607/200000)⟩, ⟨279, true, (392027/1000000)⟩, ⟨127, true, (182721/500000)⟩, ⟨234, true, (183377/500000)⟩, ⟨13, true, (424749/1000000)⟩, ⟨37, true, (3979/20000)⟩, ⟨367, true, (13367/100000)⟩, ⟨237, true, (90377/500000)⟩, ⟨27, true, (56257/500000)⟩, ⟨478, true, (65329/500000)⟩, ⟨16, true, (133969/1000000)⟩, ⟨57, true, (257871/1000000)⟩, ⟨259, true, (472959/1000000)⟩, ⟨249, true, (285607/500000)⟩, ⟨123, true, (403943/1000000)⟩, ⟨246, true, (125137/500000)⟩, ⟨126, true, (2561/25000)⟩, ⟨356, false, (659989/1000000)⟩, ⟨456, true, (134119/1000000)⟩, ⟨139, true, (167159/1000000)⟩, ⟨158, false, (50474640249/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (51361471943/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (5252882073/20000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (328507/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (149738081/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (5437679/50200000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (336982861277/500000000000)⟩, ⟨245, true, (11639528057/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (328507/500000)⟩, ⟨29, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (11311885709/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 18, 19, 22, 27, 31, 32, 34, 52, 53, 54, 55, 56, 58, 59, 60, 61, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.polynomial 17, [59, 61, 53, 21, 8, 62, 36], ⟨146, true, (24287/125000)⟩⟩, ⟨.polynomial 42, [57, 62, 54, 21, 8, 63, 37], ⟨156, true, (98899/500000)⟩⟩, ⟨.polynomial 18, [66, 57, 12, 62, 65, 58, 40], ⟨147, true, (112163/500000)⟩⟩, ⟨.polynomial 20, [76, 56, 71, 25, 74, 59, 45], ⟨256, true, (176189/1000000)⟩⟩, ⟨.polynomial 43, [75, 31, 65, 16, 74, 57, 41], ⟨69, true, (9867/100000)⟩⟩, ⟨.polynomial 21, [70, 6, 55, 27, 68, 61, 37], ⟨257, true, (147671/1000000)⟩⟩, ⟨.polynomial 22, [29, 33, 67, 65, 27, 59, 43], ⟨469, true, (227941/1000000)⟩⟩, ⟨.polynomial 23, [3, 34, 68, 63, 27, 60, 44], ⟨569, true, (4077/20000)⟩⟩]
def state39 : List Endpoint := [⟨569, true, (4077/20000)⟩, ⟨469, true, (227941/1000000)⟩, ⟨257, true, (147671/1000000)⟩, ⟨69, true, (9867/100000)⟩, ⟨256, true, (176189/1000000)⟩, ⟨147, true, (112163/500000)⟩, ⟨156, true, (98899/500000)⟩, ⟨146, true, (24287/125000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 44, [19, 52, 72, 60, 30, 25, 40], ⟨278, true, (2133/12500)⟩⟩, ⟨.polynomial 51, [9, 27, 62], ⟨13, true, (106203/250000)⟩⟩, ⟨.polynomial 46, [78, 5, 2], ⟨59, true, (1236/3125)⟩⟩, ⟨.polynomial 27, [15, 35, 64], ⟨123, true, (16161/40000)⟩⟩, ⟨.polynomial 28, [16, 73, 15], ⟨239, true, (236721/500000)⟩⟩, ⟨.polynomial 29, [9, 74, 5], ⟨259, true, (473039/1000000)⟩⟩, ⟨.polynomial 32, [11, 31, 58], ⟨148, true, (27999/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [58, 70, 34, 28, 82, 42, 61], ⟨179, true, (57409/500000)⟩⟩]
def state40 : List Endpoint := [⟨179, true, (57409/500000)⟩, ⟨148, true, (27999/62500)⟩, ⟨259, true, (473039/1000000)⟩, ⟨239, true, (236721/500000)⟩, ⟨123, true, (16161/40000)⟩, ⟨59, true, (1236/3125)⟩, ⟨13, true, (106203/250000)⟩, ⟨278, true, (2133/12500)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [57, 14, 34, 84, 90, 81, 80], ⟨246, true, (10011/40000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,7, false⟩, [57, 9, 12, 85, 33, 11, 26], ⟨267, true, (39289/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [57, 76, 81, 33, 14, 25, 44], ⟨567, true, (89097/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [58, 77, 82, 34, 5, 25, 67], ⟨579, true, (2323/12500)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [57, 73, 44, 24, 29, 71, 4], ⟨679, true, (142031/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [57, 24, 82, 25, 93, 11, 88], ⟨16, true, (133981/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [57, 21, 46, 5, 88, 79, 27], ⟨368, true, (106701/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [56, 21, 47, 19, 86, 73, 20], ⟨467, true, (121381/1000000)⟩⟩]
def state41 : List Endpoint := [⟨467, true, (121381/1000000)⟩, ⟨368, true, (106701/1000000)⟩, ⟨16, true, (133981/1000000)⟩, ⟨679, true, (142031/1000000)⟩, ⟨579, true, (2323/12500)⟩, ⟨567, true, (89097/500000)⟩, ⟨267, true, (39289/250000)⟩, ⟨246, true, (10011/40000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [55, 71, 25, 79, 81, 73, 9], ⟨478, true, (26133/200000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,2, false⟩, [50, 6, 39, 80, 100, 98, 96], ⟨27, true, (112523/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [56, 6, 77, 81, 79, 24, 71], ⟨167, true, (105943/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [56, 71, 2, 24, 38, 15, 93], ⟨237, true, (90391/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [56, 72, 30, 75, 35, 81, 5], ⟨367, true, (133689/1000000)⟩⟩, ⟨.polynomial 0, [29, 7, 82], ⟨13, true, (53103/125000)⟩⟩, ⟨.polynomial 35, [2, 93, 88], ⟨234, true, (183391/500000)⟩⟩, ⟨.polynomial 48, [94, 22, 6], ⟨248, true, (78861/200000)⟩⟩]
def state42 : List Endpoint := [⟨248, true, (78861/200000)⟩, ⟨234, true, (183391/500000)⟩, ⟨13, true, (53103/125000)⟩, ⟨367, true, (133689/1000000)⟩, ⟨237, true, (90391/500000)⟩, ⟨167, true, (105943/1000000)⟩, ⟨27, true, (112523/1000000)⟩, ⟨478, true, (26133/200000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨248, true, (78861/200000)⟩, ⟨234, true, (183391/500000)⟩, ⟨13, true, (53103/125000)⟩, ⟨367, true, (133689/1000000)⟩, ⟨237, true, (90391/500000)⟩, ⟨167, true, (105943/1000000)⟩, ⟨27, true, (112523/1000000)⟩, ⟨478, true, (26133/200000)⟩, ⟨467, true, (121381/1000000)⟩, ⟨679, true, (142031/1000000)⟩, ⟨579, true, (2323/12500)⟩, ⟨567, true, (89097/500000)⟩, ⟨267, true, (39289/250000)⟩, ⟨246, true, (10011/40000)⟩, ⟨259, true, (473039/1000000)⟩, ⟨239, true, (236721/500000)⟩, ⟨123, true, (16161/40000)⟩, ⟨59, true, (1236/3125)⟩, ⟨469, true, (227941/1000000)⟩, ⟨369, true, (171857/1000000)⟩, ⟨126, true, (2561/25000)⟩, ⟨456, true, (134119/1000000)⟩, ⟨139, true, (167159/1000000)⟩, ⟨158, false, (50474640249/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (51361471943/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨157, true, (5252882073/20000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (328507/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (149738081/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (5437679/50200000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (336982861277/500000000000)⟩, ⟨245, true, (11639528057/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (328507/500000)⟩, ⟨29, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 18, 19, 20, 21, 25, 35, 56, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 105] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.polynomial 36, [13, 54, 18], ⟨249, true, (35701/62500)⟩⟩, ⟨.polynomial 38, [21, 13, 6], ⟨127, true, (365539/1000000)⟩⟩, ⟨.polynomial 39, [14, 56, 11], ⟨279, true, (392187/1000000)⟩⟩, ⟨.polynomial 50, [54, 6, 11], ⟨346, true, (34807/100000)⟩⟩, ⟨.polynomial 40, [52, 7, 15], ⟨356, true, (404883/1000000)⟩⟩, ⟨.polynomial 5, [53, 49, 15], ⟨359, true, (1162/3125)⟩⟩, ⟨.polynomial 8, [22, 56, 65, 58, 40], ⟨138, true, (70497/500000)⟩⟩, ⟨.polynomial 11, [26, 71, 61, 68, 22, 67, 42], ⟨236, true, (208611/1000000)⟩⟩]
def state43 : List Endpoint := [⟨236, true, (208611/1000000)⟩, ⟨138, true, (70497/500000)⟩, ⟨359, true, (1162/3125)⟩, ⟨356, true, (404883/1000000)⟩, ⟨346, true, (34807/100000)⟩, ⟨279, true, (392187/1000000)⟩, ⟨127, true, (365539/1000000)⟩, ⟨249, true, (35701/62500)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 12, [54, 25, 47, 69, 30, 68, 44], ⟨369, true, (42967/250000)⟩⟩, ⟨.polynomial 49, [57, 9, 54, 67, 56, 65, 43], ⟨578, true, (947/10000)⟩⟩, ⟨.polynomial 15, [48, 11, 55, 67, 3, 66, 39], ⟨137, true, (4163/25000)⟩⟩, ⟨.polynomial 17, [63, 65, 57, 10, 7, 66, 42], ⟨146, true, (194301/1000000)⟩⟩, ⟨.polynomial 42, [61, 66, 58, 26, 7, 67, 43], ⟨156, true, (98907/500000)⟩⟩, ⟨.polynomial 18, [70, 61, 11, 66, 69, 62, 46], ⟨147, true, (112171/500000)⟩⟩, ⟨.polynomial 20, [78, 60, 74, 30, 77, 63, 51], ⟨256, true, (881/5000)⟩⟩, ⟨.polynomial 43, [78, 37, 69, 17, 77, 61, 47], ⟨69, true, (2467/25000)⟩⟩]
def state44 : List Endpoint := [⟨69, true, (2467/25000)⟩, ⟨256, true, (881/5000)⟩, ⟨147, true, (112171/500000)⟩, ⟨156, true, (98907/500000)⟩, ⟨146, true, (194301/1000000)⟩, ⟨137, true, (4163/25000)⟩, ⟨578, true, (947/10000)⟩, ⟨369, true, (42967/250000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 21, [74, 5, 59, 32, 72, 65, 43], ⟨257, true, (923/6250)⟩⟩, ⟨.polynomial 23, [2, 39, 71, 66, 31, 63, 49], ⟨569, true, (25483/125000)⟩⟩, ⟨.polynomial 46, [78, 2, 0], ⟨59, true, (49443/125000)⟩⟩, ⟨.polynomial 27, [11, 39, 65], ⟨123, true, (404051/1000000)⟩⟩, ⟨.polynomial 28, [12, 74, 11], ⟨239, true, (473479/1000000)⟩⟩, ⟨.polynomial 29, [6, 75, 3], ⟨259, true, (59133/125000)⟩⟩, ⟨.polynomial 32, [8, 29, 60], ⟨148, true, (448007/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,7, false⟩, [58, 5, 7, 83, 29, 6, 20], ⟨267, true, (157187/1000000)⟩⟩]
def state45 : List Endpoint := [⟨267, true, (157187/1000000)⟩, ⟨148, true, (448007/1000000)⟩, ⟨259, true, (59133/125000)⟩, ⟨239, true, (473479/1000000)⟩, ⟨123, true, (404051/1000000)⟩, ⟨59, true, (49443/125000)⟩, ⟨569, true, (25483/125000)⟩, ⟨257, true, (923/6250)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [58, 75, 80, 28, 9, 19, 45], ⟨567, true, (89101/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [59, 76, 81, 29, 3, 19, 66], ⟨579, true, (185847/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [56, 14, 46, 39, 85, 76, 19], ⟨368, true, (6669/62500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [53, 67, 16, 75, 77, 69, 4], ⟨478, true, (130667/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [53, 2, 72, 76, 74, 15, 67], ⟨167, true, (21189/200000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [53, 67, 1, 15, 30, 9, 88], ⟨237, true, (180791/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [53, 68, 20, 70, 25, 76, 3], ⟨367, true, (26739/200000)⟩⟩, ⟨.polynomial 35, [1, 87, 82], ⟨234, true, (366791/1000000)⟩⟩]
def state46 : List Endpoint := [⟨234, true, (366791/1000000)⟩, ⟨367, true, (26739/200000)⟩, ⟨237, true, (180791/1000000)⟩, ⟨167, true, (21189/200000)⟩, ⟨478, true, (130667/1000000)⟩, ⟨368, true, (6669/62500)⟩, ⟨579, true, (185847/1000000)⟩, ⟨567, true, (89101/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨234, true, (366791/1000000)⟩, ⟨367, true, (26739/200000)⟩, ⟨167, true, (21189/200000)⟩, ⟨478, true, (130667/1000000)⟩, ⟨567, true, (89101/500000)⟩, ⟨267, true, (157187/1000000)⟩, ⟨259, true, (59133/125000)⟩, ⟨239, true, (473479/1000000)⟩, ⟨123, true, (404051/1000000)⟩, ⟨59, true, (49443/125000)⟩, ⟨369, true, (42967/250000)⟩, ⟨126, true, (2561/25000)⟩, ⟨139, true, (167159/1000000)⟩, ⟨148, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (51361471943/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨157, true, (5252882073/20000000000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (328507/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (149738081/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (5437679/50200000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (336982861277/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (328507/500000)⟩, ⟨26, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩]
theorem retainChecked47 : references state46 [0, 1, 3, 4, 7, 8, 10, 11, 12, 13, 23, 52, 54, 56, 58, 59, 60, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 95, 96] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.polynomial 38, [11, 5, 2], ⟨127, true, (91393/250000)⟩⟩, ⟨.polynomial 40, [33, 2, 5], ⟨356, true, (404897/1000000)⟩⟩, ⟨.polynomial 8, [10, 36, 44, 38, 23], ⟨138, true, (70499/500000)⟩⟩, ⟨.polynomial 11, [13, 49, 41, 47, 10, 46, 25], ⟨236, true, (10431/50000)⟩⟩, ⟨.polynomial 12, [35, 13, 30, 48, 16, 47, 27], ⟨369, true, (171871/1000000)⟩⟩, ⟨.polynomial 15, [30, 5, 35, 46, 2, 45, 22], ⟨137, true, (83261/500000)⟩⟩, ⟨.polynomial 42, [39, 44, 37, 12, 4, 45, 24], ⟨156, true, (197819/1000000)⟩⟩, ⟨.polynomial 18, [48, 39, 6, 44, 47, 40, 27], ⟨147, true, (56087/250000)⟩⟩]
def state47 : List Endpoint := [⟨147, true, (56087/250000)⟩, ⟨156, true, (197819/1000000)⟩, ⟨137, true, (83261/500000)⟩, ⟨369, true, (171871/1000000)⟩, ⟨236, true, (10431/50000)⟩, ⟨138, true, (70499/500000)⟩, ⟨356, true, (404897/1000000)⟩, ⟨127, true, (91393/250000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 20, [54, 39, 51, 16, 53, 41, 32], ⟨256, true, (44051/250000)⟩⟩, ⟨.polynomial 44, [9, 34, 50, 39, 17, 12, 24], ⟨278, true, (21333/125000)⟩⟩, ⟨.polynomial 27, [6, 21, 41], ⟨123, true, (20203/50000)⟩⟩, ⟨.polynomial 28, [7, 49, 6], ⟨239, true, (473491/1000000)⟩⟩, ⟨.polynomial 32, [4, 15, 37], ⟨148, true, (89603/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [32, 44, 24, 9, 3, 43, 38], ⟨678, true, (103943/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [30, 7, 25, 5, 54, 43, 6], ⟨467, true, (30347/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [29, 42, 9, 47, 49, 43, 2], ⟨478, true, (32667/250000)⟩⟩]
def state48 : List Endpoint := [⟨478, true, (32667/250000)⟩, ⟨467, true, (30347/250000)⟩, ⟨678, true, (103943/1000000)⟩, ⟨148, true, (89603/200000)⟩, ⟨239, true, (473491/1000000)⟩, ⟨123, true, (20203/50000)⟩, ⟨278, true, (21333/125000)⟩, ⟨256, true, (44051/250000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨478, true, (32667/250000)⟩, ⟨467, true, (30347/250000)⟩, ⟨678, true, (103943/1000000)⟩, ⟨239, true, (473491/1000000)⟩, ⟨123, true, (20203/50000)⟩, ⟨147, true, (56087/250000)⟩, ⟨369, true, (171871/1000000)⟩, ⟨234, true, (366791/1000000)⟩, ⟨126, true, (2561/25000)⟩, ⟨148, false, (189/251)⟩, ⟨134, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨178, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (336982861277/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (328507/500000)⟩, ⟨25, true, (5966112967/31500500000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 4, 5, 8, 11, 16, 27, 29, 31, 35, 38, 41, 46, 47, 51, 54, 56, 57, 58, 59, 60, 62] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [9, 13, 0, 5, 7, 4, 20], ⟨237, true, (90397/500000)⟩⟩, ⟨.polynomial 35, [0, 19, 17], ⟨234, true, (183397/500000)⟩⟩, ⟨.polynomial 53, [3, 2, 4], ⟨468, true, (355999/1000000)⟩⟩, ⟨.polynomial 11, [9, 26, 20, 25, 6, 24, 15], ⟨236, true, (104311/500000)⟩⟩, ⟨.polynomial 44, [2, 17, 23, 18, 8, 4, 14], ⟨278, true, (85333/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [16, 20, 13, 1, 0, 19, 18], ⟨678, true, (12993/125000)⟩⟩]
def state49 : List Endpoint := [⟨678, true, (12993/125000)⟩, ⟨278, true, (85333/500000)⟩, ⟨236, true, (104311/500000)⟩, ⟨468, true, (355999/1000000)⟩, ⟨234, true, (183397/500000)⟩, ⟨237, true, (90397/500000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def factor0 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-355999/1000000),[])]
def factor1 : Polynomial := [(-1,[8, 11]), (1,[7, 8]), (1,[6, 11]), (1,[9, 10]), (-1,[6, 9]), (-1,[7, 10]), ((-12993/125000),[])]
def factor2 : Polynomial := [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2]
theorem coordinateFactors_hold (_p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state49, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨468, true, (355999/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((355999/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨678, true, (12993/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) false hs (by decide) (by decide +kernel)
    change (((12993/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨247, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,7)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(266629/1000000)), ((31/251),(380603/1000000)), ((328507/500000),(220/251)), ((577879/1000000),(220/251)), ((328507/500000),(220/251)), ((733371/1000000),(220/251)), ((43301/200000),(12971/40000)), ((89223/200000),(110777/200000)), ((271493/500000),(156699/200000)), ((9793/31250),(110777/200000)), ((101431/125000),1), ((31/251),(411711/1000000)), ((31/251),(365079/1000000)), ((175409/200000),1)]

def cutGroup0 : List Cut := [⟨0,3,true,(577879/1000000)⟩, ⟨1,9,true,(9793/31250)⟩, ⟨1,11,false,(411711/1000000)⟩, ⟨2,8,true,(271493/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state49, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hAFP hAEQ hAPS hBEQ hBHP hBPS hCFQ hCQS hHQR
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
  have hkept26 := retain_endpoints hstate25 retainChecked26
  have hstate26 := replayWithCorners_sound hs hx hr hkept26 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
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
  have hkept43 := retain_endpoints hstate42 retainChecked43
  have hstate43 := replayWithCorners_sound hs hx hr hkept43 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hkept47 := retain_endpoints hstate46 retainChecked47
  have hstate47 := replayWithCorners_sound hs hx hr hkept47 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hkept49 := retain_endpoints hstate48 retainChecked49
  have hstate49 := replayWithCorners_sound hs hx hr hkept49 checked49
  exact coordinate_bounds p hbox hs hstate49


end Stage1

theorem bounds_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRpmpmmppp.bounds_hold p hc  hAFP hAEQ hAPS hBEQ hBHP hBPS hCFQ hCQS
  have hbox := Stage0.phaseOne_box p hc hbox hAFP hAEQ hAPS hBEQ hBHP hBPS hCFQ hCQS hHQR
  exact Stage1.phaseOne_box p hc hbox hAFP hAEQ hAPS hBEQ hBHP hBPS hCFQ hCQS hHQR

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.BoundsRpmpmmpppm
