module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABFS
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABFSBoundsRmppmm

/-! The scalar contradiction of the AB/FS route Rmppmmpmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_FS.Rmppmmpmm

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

open MixedSigns.AB_FS (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (6,8,0) false, Bracket.fact (6,8,1) true, Bracket.fact (6,8,9) true, Bracket.fact (1,7,8) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (2,4,6) true, Bracket.fact (0,7,8) false, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,7,9) true, Bracket.fact (4,7,9) false, Bracket.fact (7,8,9) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 5)
    (hbox : BoundsRmppmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,7,9) true :: Bracket.fact (4,7,9) false :: Bracket.fact (7,8,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) false hEQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) false hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-300745943379/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,4,7) true) := by
    apply Bracket.fact_intro (0,4,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 0 4 7 false
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((-16395541/6250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,4,7) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-36302948619/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,7,8) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,4,6) true) := by
    apply Bracket.fact_intro (2,4,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 2 4 6 false
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((-4675922723/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,4,6) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-12518616799/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,4,7) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-21181229563/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,1,7) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-30393145933/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,6,8) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-6813568467/31250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,7,8) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((45508516443/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,7,9) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-349281/1000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (3,5,6) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (3,6,9) false) := by
    apply Bracket.fact_intro (3,6,9) false
    have hl := p.domain.abs_clearance (a := 3) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 3 6 9 true
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((2070054531/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (3,6,9) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((7137943/781250000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (4,1,6) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-840981963/6250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb13 := (Bracket.fact (4,6,9) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-143292045177/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-109780318077/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (5,7,8) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (1,7,8) false) := by
    apply Bracket.fact_intro (1,7,8) false
    have hl := p.domain.abs_clearance (a := 1) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 1 7 8 true
            [(1,[8, 11]), (-1,[5, 8]), (-1,[9, 10]), (1,[5, 10])] ((12269914517/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb16 := (Bracket.fact (1,7,8) false) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-56661558489/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb17 := (Bracket.fact (6,8,9) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (6,8,1) true) := by
    have hout : ¬ InTriangle (W 1) (W 8) (W 6) (W 3) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 7 (j := 1) (k := 4) (by decide) (by decide)) ((hP 7).le) (p.vertex_edge_nonneg 7 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 6 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,3,1)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (3,8,1)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (6,8,1) true
    change 0 < sarea (W 6) (W 8) (W 1)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb18 := (Bracket.fact (6,8,1) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (6,8,0) false) := by
    have hout : ¬ InTriangle (W 0) (W 6) (W 8) (W 4) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        ((hP 0)) (p.vertex_edge_nonneg 0 3) (p.vertex_edge_nonneg 0 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 8 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,0)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (4,6,0)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (6,8,0) false
    exact h
  let tb19 := (Bracket.fact (6,8,0) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (0,5,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 5) (V 0) (V 1) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 5) (j := 0) (k := 1) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.1
      rw [← sarea_cycle (V 5) (V 0) (V 1)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 0 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,7)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (2,5,7)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (0,5,7) true
    change 0 < sarea (W 0) (W 5) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb20 := (Bracket.fact (0,5,7) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (0,5,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 0) (V 5) (V 6) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 6 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 5 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hfar hnear
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 0 5 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,9,6)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (9,0,6)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (0,5,6) false
    exact h
  let tb21 := (Bracket.fact (0,5,6) false) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  exact ht21

def seeds : List Endpoint := [⟨areaIndex (5,8,9), false, (2894666511/5000000000)⟩, ⟨areaIndex (4,8,9), false, (125950385397/250000000000)⟩, ⟨areaIndex (4,1,8), false, (7736229697/12500000000)⟩, ⟨areaIndex (4,5,8), false, (47179661313/250000000000)⟩, ⟨areaIndex (3,8,9), false, (119125888053/250000000000)⟩, ⟨areaIndex (3,5,9), false, (317249/500000)⟩, ⟨areaIndex (3,5,8), false, (269439/1000000)⟩, ⟨areaIndex (3,5,1), false, (847127/1000000)⟩, ⟨areaIndex (3,4,9), false, (20477296227/31250000000)⟩, ⟨areaIndex (3,4,8), false, (40978169193/250000000000)⟩, ⟨areaIndex (3,4,5), false, (269439/1000000)⟩, ⟨areaIndex (2,1,9), false, (235156184533/500000000000)⟩, ⟨areaIndex (2,5,9), false, (317249/500000)⟩, ⟨areaIndex (2,5,1), false, (198255756053/250000000000)⟩, ⟨areaIndex (2,4,9), false, (162264038811/200000000000)⟩, ⟨areaIndex (2,4,1), false, (13052747781/15625000000)⟩, ⟨areaIndex (2,3,5), false, (680711/1000000)⟩, ⟨areaIndex (0,8,9), false, (215849/250000)⟩, ⟨areaIndex (0,1,8), false, (89603/125000)⟩, ⟨areaIndex (0,5,9), false, (68477879401/125000000000)⟩, ⟨areaIndex (0,5,8), false, (215849/250000)⟩, ⟨areaIndex (0,5,1), false, (75905120581/125000000000)⟩, ⟨areaIndex (0,4,9), false, (790004761731/1000000000000)⟩, ⟨areaIndex (0,4,8), false, (152087/250000)⟩, ⟨areaIndex (0,4,1), false, (89603/125000)⟩, ⟨areaIndex (0,4,5), false, (611234834679/1000000000000)⟩, ⟨areaIndex (0,3,9), false, (198724900623/250000000000)⟩, ⟨areaIndex (0,3,7), false, (170628237097/250000000000)⟩, ⟨areaIndex (0,3,1), false, (75905120581/125000000000)⟩, ⟨areaIndex (0,3,5), false, (847127/1000000)⟩, ⟨areaIndex (0,3,4), false, (87161386317/125000000000)⟩, ⟨areaIndex (0,2,9), false, (59524387551/125000000000)⟩, ⟨areaIndex (0,2,7), false, (28375792207/62500000000)⟩, ⟨areaIndex (0,2,5), false, (19934336773/31250000000)⟩, ⟨areaIndex (7,8,9), true, (93/1000)⟩, ⟨areaIndex (1,7,9), true, (93/1000)⟩, ⟨areaIndex (5,7,9), true, (93/1000)⟩, ⟨areaIndex (5,6,9), true, (279/1000)⟩, ⟨areaIndex (5,6,7), true, (93/1000)⟩, ⟨areaIndex (5,1,9), true, (93/1000)⟩, ⟨areaIndex (5,1,8), true, (463725907637/1000000000000)⟩, ⟨areaIndex (5,1,7), true, (93/1000)⟩, ⟨areaIndex (5,1,6), true, (279/1000)⟩, ⟨areaIndex (4,8,9), true, (279/1000)⟩, ⟨areaIndex (4,7,9), true, (93/1000)⟩, ⟨areaIndex (4,1,9), true, (279/1000)⟩, ⟨areaIndex (4,1,7), true, (93/1000)⟩, ⟨areaIndex (4,5,8), true, (93/1000)⟩, ⟨areaIndex (4,5,6), true, (187128467531/1000000000000)⟩, ⟨areaIndex (4,5,1), true, (279/1000)⟩, ⟨areaIndex (3,7,9), true, (93/1000)⟩, ⟨areaIndex (3,1,6), true, (93/1000)⟩, ⟨areaIndex (3,5,7), true, (138981/1000000)⟩, ⟨areaIndex (3,5,1), true, (730561/1000000)⟩, ⟨areaIndex (3,4,8), true, (93/1000)⟩, ⟨areaIndex (3,4,7), true, (108966004297/500000000000)⟩, ⟨areaIndex (3,4,6), true, (61047729639/250000000000)⟩, ⟨areaIndex (3,4,1), true, (62142391483/125000000000)⟩, ⟨areaIndex (3,4,5), true, (152873/1000000)⟩, ⟨areaIndex (2,8,9), true, (42513525453/125000000000)⟩, ⟨areaIndex (2,7,8), true, (6813568467/31250000000)⟩, ⟨areaIndex (2,6,9), true, (93/1000)⟩, ⟨areaIndex (2,1,9), true, (279/1000)⟩, ⟨areaIndex (2,1,8), true, (156318860939/500000000000)⟩, ⟨areaIndex (2,1,6), true, (93/1000)⟩, ⟨areaIndex (2,5,9), true, (279/1000)⟩, ⟨areaIndex (2,5,8), true, (277167547961/1000000000000)⟩, ⟨areaIndex (2,5,1), true, (347/500)⟩, ⟨areaIndex (2,4,9), true, (211065419731/500000000000)⟩, ⟨areaIndex (2,4,1), true, (33391356071/62500000000)⟩, ⟨areaIndex (2,4,5), true, (30877326649/125000000000)⟩, ⟨areaIndex (2,3,8), true, (93/1000)⟩, ⟨areaIndex (2,3,7), true, (156650432809/1000000000000)⟩, ⟨areaIndex (2,3,1), true, (279/1000)⟩, ⟨areaIndex (2,3,5), true, (252563/1000000)⟩, ⟨areaIndex (0,7,8), true, (279/1000)⟩, ⟨areaIndex (0,6,7), true, (93/1000)⟩, ⟨areaIndex (0,1,9), true, (93/1000)⟩, ⟨areaIndex (0,1,8), true, (279/1000)⟩, ⟨areaIndex (0,5,9), true, (279/1000)⟩, ⟨areaIndex (0,5,8), true, (536083099313/1000000000000)⟩, ⟨areaIndex (0,5,7), true, (93/1000)⟩, ⟨areaIndex (0,5,6), true, (93/1000)⟩, ⟨areaIndex (0,4,9), true, (347/500)⟩, ⟨areaIndex (0,4,7), true, (279/1000)⟩, ⟨areaIndex (0,4,6), true, (93/1000)⟩, ⟨areaIndex (0,3,8), true, (1541473687/12500000000)⟩, ⟨areaIndex (0,3,6), true, (93/1000)⟩, ⟨areaIndex (0,3,5), true, (730561/1000000)⟩, ⟨areaIndex (0,3,4), true, (388765165321/1000000000000)⟩, ⟨areaIndex (0,2,9), true, (279/1000)⟩, ⟨areaIndex (0,2,8), true, (1541473687/12500000000)⟩, ⟨areaIndex (0,2,7), true, (279/1000)⟩, ⟨areaIndex (0,2,6), true, (93/1000)⟩, ⟨areaIndex (0,2,1), true, (93/1000)⟩, ⟨areaIndex (0,2,3), true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRmppmm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) false (2894666511/5000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((2894666511/5000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,8,9) false (125950385397/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((125950385397/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (7736229697/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((7736229697/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,8) true (47179661313/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 4 5 8 true
              [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), (1,[]), (1,[3, 10])] ((47179661313/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (119125888053/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((119125888053/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (317249/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((317249/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (269439/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((269439/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (847127/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((847127/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (20477296227/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((20477296227/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,8) false (40978169193/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 3 4 8 false
              [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3])] ((40978169193/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (269439/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((269439/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (235156184533/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((235156184533/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (317249/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((317249/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (198255756053/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((198255756053/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (162264038811/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((162264038811/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (13052747781/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((13052747781/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (680711/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((680711/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (215849/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((215849/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (89603/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((89603/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (68477879401/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((68477879401/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (215849/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((215849/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (75905120581/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((75905120581/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (790004761731/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((790004761731/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (152087/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((152087/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (89603/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((89603/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (611234834679/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((611234834679/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (198724900623/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((198724900623/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,7) true (170628237097/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 0 3 7 true
              [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8])] ((170628237097/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (75905120581/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((75905120581/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (847127/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((847127/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (87161386317/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((87161386317/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (59524387551/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((59524387551/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,7) true (28375792207/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 0 2 7 true
              [(1,[1, 9]), (-1,[0, 1]), (1,[0, 8])] ((28375792207/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (19934336773/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((19934336773/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (463725907637/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-463725907637/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (187128467531/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-187128467531/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,7) true (138981/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 3 5 7 false
              [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-138981/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,5,1) true (730561/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-730561/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (108966004297/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-108966004297/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,6) true (61047729639/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 3 4 6 false
              [(-1,[7]), (1,[2, 7]), (1,[3, 6]), (-1,[2, 3])] ((-61047729639/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (62142391483/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-62142391483/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (152873/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-152873/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,8,9) true (42513525453/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 2 8 9 false
              [(-1,[10, 13]), (1,[1, 13]), (1,[11, 12]), (-1,[1, 11])] ((-42513525453/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,7,8) false (6813568467/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 2 7 8 true
              [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-6813568467/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,8) false (156318860939/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 2 1 8 true
              [(-1,[1, 11]), (-1,[5, 10]), (1,[1, 5])] ((-156318860939/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,8) false (277167547961/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 2 5 8 true
              [(1,[4, 11]), (-1,[1, 11]), (-1,[10]), (1,[1])] ((-277167547961/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,9) true (211065419731/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-211065419731/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,1) true (33391356071/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-33391356071/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (30877326649/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-30877326649/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,3,7) true (156650432809/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 2 3 7 false
              [(-1,[2, 9]), (1,[1, 9])] ((-156650432809/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,3,5) true (252563/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 2 3 5 false
              [(-1,[2]), (1,[1])] ((-252563/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (536083099313/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-536083099313/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,8) true (1541473687/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 0 3 8 false
              [(-1,[2, 11]), (1,[0, 2]), (-1,[0, 10])] ((-1541473687/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (730561/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-730561/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (388765165321/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-388765165321/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,8) true (1541473687/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 0 2 8 false
              [(-1,[1, 11]), (1,[0, 1]), (-1,[0, 10])] ((-1541473687/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [(rel.index facts true).getD []]
end C0

namespace C1
def rel : Relation := Relation.fan (0,4,5) 6
def clause : Clause := [(rel.index facts true).getD []]
end C1

namespace C2
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C2

namespace C3
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C3

namespace C4
def rel : Relation := Relation.fan (4,8,9) 7
def clause : Clause := [(rel.index facts false).getD []]
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,2,3,4,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨0,2,3,5,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨0,2,3,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨0,3,4,5,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨0,4,5,6,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨2,5,1,6,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨2,1,6,8,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨3,0,4,8,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨3,2,4,5,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨3,2,5,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨4,0,3,8,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨4,2,3,5,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨5,0,2,1,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨5,0,4,1,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨5,0,1,7,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨1,2,3,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C22

namespace C23
def rel : Relation := Relation.plucker ⟨1,3,4,5,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C23

namespace C24
def rel : Relation := Relation.plucker ⟨6,0,4,5,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C24

namespace C25
def rel : Relation := Relation.plucker ⟨9,0,2,4,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C25

namespace C26
def rel : Relation := Relation.plucker ⟨9,0,4,7,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C26

namespace C27
def rel : Relation := Relation.plucker ⟨9,2,4,7,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C27

namespace C28
def rel : Relation := Relation.plucker ⟨9,3,4,7,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C28

namespace C29
def rel : Relation := Relation.six 0 4 2 3 1 6
def clause : Clause := [(rel.index facts false).getD []]
end C29

namespace C30
def rel : Relation := Relation.six 0 4 3 5 1 6
def clause : Clause := [(rel.index facts false).getD []]
end C30

namespace C31
def rel : Relation := Relation.six 0 5 3 4 7 9
def clause : Clause := [(rel.index facts true).getD []]
end C31

namespace C32
def rel : Relation := Relation.six 0 5 4 7 8 9
def clause : Clause := [(rel.index facts true).getD []]
end C32

namespace C33
def rel : Relation := Relation.six 0 1 4 7 8 9
def clause : Clause := [(rel.index facts true).getD []]
end C33

namespace C34
def rel : Relation := Relation.six 0 6 3 4 5 8
def clause : Clause := [(rel.index facts false).getD []]
end C34

namespace C35
def rel : Relation := Relation.six 0 7 2 1 6 9
def clause : Clause := [(rel.index facts true).getD []]
end C35

namespace C36
def rel : Relation := Relation.six 0 9 3 4 1 6
def clause : Clause := [(rel.index facts true).getD []]
end C36

namespace C37
def rel : Relation := Relation.six 2 1 0 3 5 9
def clause : Clause := [(rel.index facts true).getD []]
end C37

namespace C38
def rel : Relation := Relation.six 2 6 0 3 4 9
def clause : Clause := [(rel.index facts true).getD []]
end C38

namespace C39
def rel : Relation := Relation.six 2 6 4 7 8 9
def clause : Clause := [(rel.index facts true).getD []]
end C39

namespace C40
def rel : Relation := Relation.six 2 9 0 4 6 7
def clause : Clause := [(rel.index facts true).getD []]
end C40

namespace C41
def rel : Relation := Relation.six 2 9 0 6 7 8
def clause : Clause := [(rel.index facts true).getD []]
end C41

namespace C42
def rel : Relation := Relation.six 2 9 5 1 6 7
def clause : Clause := [(rel.index facts true).getD []]
end C42

namespace C43
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [(rel.index facts false).getD []]
end C43

namespace C44
def rel : Relation := Relation.six 3 9 0 5 1 7
def clause : Clause := [(rel.index facts true).getD []]
end C44

namespace C45
def rel : Relation := Relation.six 4 7 2 3 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C45

namespace C46
def rel : Relation := Relation.six 1 6 0 3 5 8
def clause : Clause := [(rel.index facts true).getD []]
end C46

namespace C47
def rel : Relation := Relation.six 6 7 0 2 3 5
def clause : Clause := [(rel.index facts true).getD []]
end C47

namespace C48
def rel : Relation := Relation.six 6 9 2 3 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C48

namespace C49
def rel : Relation := Relation.six 6 9 2 5 1 8
def clause : Clause := [(rel.index facts false).getD []]
end C49

namespace C50
def rel : Relation := Relation.six 7 9 0 3 5 8
def clause : Clause := [(rel.index facts false).getD []]
end C50

namespace C51
def rel : Relation := Relation.six 7 9 2 3 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C51

namespace C52
def rel : Relation := Relation.affine (0,2,6,7)
def clause : Clause := [(rel.index facts false).getD []]
end C52

namespace C53
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C53

namespace C54
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [(rel.index facts false).getD []]
end C54

namespace C55
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [(rel.index facts false).getD []]
end C55

namespace C56
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [(rel.index facts true).getD []]
end C56

namespace C57
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C57

namespace C58
def rel : Relation := Relation.affine (0,4,6,7)
def clause : Clause := [(rel.index facts false).getD []]
end C58

namespace C59
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C59

namespace C60
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C60

namespace C61
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [(rel.index facts false).getD []]
end C61

namespace C62
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [(rel.index facts true).getD []]
end C62

namespace C63
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C63

namespace C64
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C64

namespace C65
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C65

namespace C66
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C66

namespace C67
def rel : Relation := Relation.affine (2,1,6,9)
def clause : Clause := [(rel.index facts true).getD []]
end C67

namespace C68
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C68

namespace C69
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C69

namespace C70
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C70

namespace C71
def rel : Relation := Relation.affine (4,7,8,9)
def clause : Clause := [(rel.index facts false).getD []]
end C71

namespace C72
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C72

namespace C73
def rel : Relation := Relation.affine (5,7,8,9)
def clause : Clause := [(rel.index facts false).getD []]
end C73

namespace C74
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C74

namespace C75
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C75

namespace C76
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C76

namespace C77
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C77

namespace C78
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [(rel.index facts true).getD []]
end C78

namespace C79
def rel : Relation := Relation.fan (0,4,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C79

namespace C80
def rel : Relation := Relation.fan (0,5,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C80

namespace C81
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C81

namespace C82
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C82

namespace C83
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C83

namespace C84
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C84

namespace C85
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C85

namespace C86
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [(rel.index facts false).getD []]
end C86

namespace C87
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C87

namespace C88
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [(rel.index facts true).getD []]
end C88

namespace C89
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [(rel.index facts false).getD []]
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨0,3,4,6,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨0,4,6,7,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨2,3,5,1,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨2,4,1,6,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨3,0,5,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨3,2,4,8,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C95

namespace C96
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C96

namespace C97
def rel : Relation := Relation.plucker ⟨3,5,1,6,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C97

namespace C98
def rel : Relation := Relation.plucker ⟨4,2,3,8,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C98

namespace C99
def rel : Relation := Relation.plucker ⟨5,2,1,6,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C99

namespace C100
def rel : Relation := Relation.plucker ⟨6,0,2,4,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C100

namespace C101
def rel : Relation := Relation.plucker ⟨6,0,4,1,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C101

namespace C102
def rel : Relation := Relation.plucker ⟨7,0,2,5,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C102

namespace C103
def rel : Relation := Relation.plucker ⟨7,0,4,8,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C103

namespace C104
def rel : Relation := Relation.plucker ⟨7,2,4,1,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C104

namespace C105
def rel : Relation := Relation.plucker ⟨7,2,5,1,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C105

namespace C106
def rel : Relation := Relation.six 0 5 2 3 6 9
def clause : Clause := [(rel.index facts false).getD []]
end C106

namespace C107
def rel : Relation := Relation.six 0 5 2 1 6 9
def clause : Clause := [(rel.index facts true).getD []]
end C107

namespace C108
def rel : Relation := Relation.six 0 5 3 4 8 9
def clause : Clause := [(rel.index facts true).getD []]
end C108

namespace C109
def rel : Relation := Relation.six 0 6 3 4 7 8
def clause : Clause := [(rel.index facts false).getD []]
end C109

namespace C110
def rel : Relation := Relation.six 2 8 3 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C110

namespace C111
def rel : Relation := Relation.six 2 9 0 4 5 6
def clause : Clause := [(rel.index facts false).getD []]
end C111

namespace C112
def rel : Relation := Relation.six 3 1 0 4 6 7
def clause : Clause := [(rel.index facts true).getD []]
end C112

namespace C113
def rel : Relation := Relation.six 3 1 0 4 8 9
def clause : Clause := [(rel.index facts false).getD []]
end C113

namespace C114
def rel : Relation := Relation.six 3 1 2 4 8 9
def clause : Clause := [(rel.index facts false).getD []]
end C114

namespace C115
def rel : Relation := Relation.six 4 7 2 1 8 9
def clause : Clause := [(rel.index facts false).getD []]
end C115

namespace C116
def rel : Relation := Relation.six 4 7 3 5 1 8
def clause : Clause := [(rel.index facts false).getD []]
end C116

namespace C117
def rel : Relation := Relation.six 4 7 3 6 8 9
def clause : Clause := [(rel.index facts false).getD []]
end C117

namespace C118
def rel : Relation := Relation.six 5 7 3 4 8 9
def clause : Clause := [(rel.index facts false).getD []]
end C118

namespace C119
def rel : Relation := Relation.six 1 6 0 3 4 9
def clause : Clause := [(rel.index facts false).getD []]
end C119

namespace C120
def rel : Relation := Relation.six 6 9 0 2 3 4
def clause : Clause := [(rel.index facts true).getD []]
end C120

namespace C121
def rel : Relation := Relation.six 6 9 0 2 3 8
def clause : Clause := [(rel.index facts true).getD []]
end C121

namespace C122
def rel : Relation := Relation.six 7 8 3 4 6 9
def clause : Clause := [(rel.index facts true).getD []]
end C122

namespace C123
def rel : Relation := Relation.six 7 9 2 3 4 8
def clause : Clause := [(rel.index facts false).getD []]
end C123

namespace C124
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [(rel.index facts false).getD []]
end C124

namespace C125
def rel : Relation := Relation.affine (0,4,5,8)
def clause : Clause := [(rel.index facts false).getD []]
end C125

namespace C126
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [(rel.index facts false).getD []]
end C126

namespace C127
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C127

namespace C128
def rel : Relation := Relation.affine (2,3,5,1)
def clause : Clause := [(rel.index facts true).getD []]
end C128

namespace C129
def rel : Relation := Relation.affine (3,4,8,9)
def clause : Clause := [(rel.index facts false).getD []]
end C129

namespace C130
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [(rel.index facts true).getD []]
end C130

namespace C131
def rel : Relation := Relation.supportPent (7,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C131

namespace C132
def rel : Relation := Relation.fan (0,2,9) 6
def clause : Clause := [(rel.index facts true).getD []]
end C132

namespace C133
def rel : Relation := Relation.fan (0,4,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C133

namespace C134
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C134

namespace C135
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C135

namespace C136
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [(rel.index facts true).getD []]
end C136

namespace C137
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [(rel.index facts false).getD []]
end C137

namespace C138
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [(rel.index facts false).getD []]
end C138

namespace C139
def rel : Relation := Relation.plucker ⟨0,4,1,6,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C139

namespace C140
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C140

namespace C141
def rel : Relation := Relation.plucker ⟨3,2,4,1,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C141

namespace C142
def rel : Relation := Relation.plucker ⟨4,0,1,8,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C142

namespace C143
def rel : Relation := Relation.plucker ⟨1,2,4,8,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C143

namespace C144
def rel : Relation := Relation.plucker ⟨6,0,2,3,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C144

namespace C145
def rel : Relation := Relation.plucker ⟨6,0,2,1,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C145

namespace C146
def rel : Relation := Relation.plucker ⟨6,0,3,4,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C146

namespace C147
def rel : Relation := Relation.plucker ⟨6,0,3,1,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C147

namespace C148
def rel : Relation := Relation.plucker ⟨6,2,3,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C148

namespace C149
def rel : Relation := Relation.plucker ⟨6,2,5,1,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C149

namespace C150
def rel : Relation := Relation.plucker ⟨7,4,5,6,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C150

namespace C151
def rel : Relation := Relation.plucker ⟨7,4,5,8,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C151

namespace C152
def rel : Relation := Relation.plucker ⟨8,0,3,4,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C152

namespace C153
def rel : Relation := Relation.plucker ⟨8,2,4,1,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C153

namespace C154
def rel : Relation := Relation.plucker ⟨9,0,2,3,6⟩
def clause : Clause := [(rel.index facts false).getD []]
end C154

namespace C155
def rel : Relation := Relation.plucker ⟨9,3,4,6,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C155

namespace C156
def rel : Relation := Relation.plucker ⟨9,4,1,6,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C156

namespace C157
def rel : Relation := Relation.plucker ⟨9,4,1,7,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C157

namespace C158
def rel : Relation := Relation.six 0 4 1 6 8 9
def clause : Clause := [(rel.index facts false).getD []]
end C158

namespace C159
def rel : Relation := Relation.six 0 5 3 1 6 8
def clause : Clause := [(rel.index facts true).getD []]
end C159

namespace C160
def rel : Relation := Relation.six 0 6 3 4 8 9
def clause : Clause := [(rel.index facts true).getD []]
end C160

namespace C161
def rel : Relation := Relation.six 0 6 4 7 8 9
def clause : Clause := [(rel.index facts true).getD []]
end C161

namespace C162
def rel : Relation := Relation.six 2 6 0 3 5 8
def clause : Clause := [(rel.index facts false).getD []]
end C162

namespace C163
def rel : Relation := Relation.six 3 1 4 6 8 9
def clause : Clause := [(rel.index facts true).getD []]
end C163

namespace C164
def rel : Relation := Relation.six 3 8 0 2 6 9
def clause : Clause := [(rel.index facts false).getD []]
end C164

namespace C165
def rel : Relation := Relation.six 4 5 6 7 8 9
def clause : Clause := [(rel.index facts false).getD []]
end C165

namespace C166
def rel : Relation := Relation.six 4 7 2 6 8 9
def clause : Clause := [(rel.index facts false).getD []]
end C166

namespace C167
def rel : Relation := Relation.six 4 8 0 2 6 9
def clause : Clause := [(rel.index facts true).getD []]
end C167

namespace C168
def rel : Relation := Relation.six 4 9 0 2 3 5
def clause : Clause := [(rel.index facts true).getD []]
end C168

namespace C169
def rel : Relation := Relation.six 1 6 0 4 8 9
def clause : Clause := [(rel.index facts true).getD []]
end C169

namespace C170
def rel : Relation := Relation.six 1 6 2 3 4 8
def clause : Clause := [(rel.index facts true).getD []]
end C170

namespace C171
def rel : Relation := Relation.six 1 6 2 3 5 8
def clause : Clause := [(rel.index facts true).getD []]
end C171

namespace C172
def rel : Relation := Relation.six 6 8 3 4 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C172

namespace C173
def rel : Relation := Relation.six 6 9 2 3 4 1
def clause : Clause := [(rel.index facts false).getD []]
end C173

namespace C174
def rel : Relation := Relation.six 6 9 2 3 1 8
def clause : Clause := [(rel.index facts true).getD []]
end C174

namespace C175
def rel : Relation := Relation.six 7 9 2 3 4 1
def clause : Clause := [(rel.index facts false).getD []]
end C175

namespace C176
def rel : Relation := Relation.six 7 9 2 4 1 8
def clause : Clause := [(rel.index facts false).getD []]
end C176

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause, C137.clause, C138.clause, C139.clause, C140.clause, C141.clause, C142.clause, C143.clause, C144.clause, C145.clause, C146.clause, C147.clause, C148.clause, C149.clause, C150.clause, C151.clause, C152.clause, C153.clause, C154.clause, C155.clause, C156.clause, C157.clause, C158.clause, C159.clause, C160.clause, C161.clause, C162.clause, C163.clause, C164.clause, C165.clause, C166.clause, C167.clause, C168.clause, C169.clause, C170.clause, C171.clause, C172.clause, C173.clause, C174.clause, C175.clause, C176.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs C0.rel true (by decide) (by decide +kernel),
    equation_clause hs C1.rel true (by decide) (by decide +kernel),
    equation_clause hs C2.rel true (by decide) (by decide +kernel),
    equation_clause hs C3.rel true (by decide) (by decide +kernel),
    equation_clause hs C4.rel false (by decide) (by decide +kernel),
    equation_clause hs C5.rel false (by decide) (by decide +kernel),
    equation_clause hs C6.rel false (by decide) (by decide +kernel),
    equation_clause hs C7.rel false (by decide) (by decide +kernel),
    equation_clause hs C8.rel true (by decide) (by decide +kernel),
    equation_clause hs C9.rel true (by decide) (by decide +kernel),
    equation_clause hs C10.rel true (by decide) (by decide +kernel),
    equation_clause hs C11.rel true (by decide) (by decide +kernel),
    equation_clause hs C12.rel true (by decide) (by decide +kernel),
    equation_clause hs C13.rel false (by decide) (by decide +kernel),
    equation_clause hs C14.rel true (by decide) (by decide +kernel),
    equation_clause hs C15.rel true (by decide) (by decide +kernel),
    equation_clause hs C16.rel true (by decide) (by decide +kernel),
    equation_clause hs C17.rel false (by decide) (by decide +kernel),
    equation_clause hs C18.rel false (by decide) (by decide +kernel),
    equation_clause hs C19.rel false (by decide) (by decide +kernel),
    equation_clause hs C20.rel false (by decide) (by decide +kernel),
    equation_clause hs C21.rel false (by decide) (by decide +kernel),
    equation_clause hs C22.rel false (by decide) (by decide +kernel),
    equation_clause hs C23.rel true (by decide) (by decide +kernel),
    equation_clause hs C24.rel false (by decide) (by decide +kernel),
    equation_clause hs C25.rel true (by decide) (by decide +kernel),
    equation_clause hs C26.rel true (by decide) (by decide +kernel),
    equation_clause hs C27.rel true (by decide) (by decide +kernel),
    equation_clause hs C28.rel true (by decide) (by decide +kernel),
    equation_clause hs C29.rel false (by decide) (by decide +kernel),
    equation_clause hs C30.rel false (by decide) (by decide +kernel),
    equation_clause hs C31.rel true (by decide) (by decide +kernel),
    equation_clause hs C32.rel true (by decide) (by decide +kernel),
    equation_clause hs C33.rel true (by decide) (by decide +kernel),
    equation_clause hs C34.rel false (by decide) (by decide +kernel),
    equation_clause hs C35.rel true (by decide) (by decide +kernel),
    equation_clause hs C36.rel true (by decide) (by decide +kernel),
    equation_clause hs C37.rel true (by decide) (by decide +kernel),
    equation_clause hs C38.rel true (by decide) (by decide +kernel),
    equation_clause hs C39.rel true (by decide) (by decide +kernel),
    equation_clause hs C40.rel true (by decide) (by decide +kernel),
    equation_clause hs C41.rel true (by decide) (by decide +kernel),
    equation_clause hs C42.rel true (by decide) (by decide +kernel),
    equation_clause hs C43.rel false (by decide) (by decide +kernel),
    equation_clause hs C44.rel true (by decide) (by decide +kernel),
    equation_clause hs C45.rel false (by decide) (by decide +kernel),
    equation_clause hs C46.rel true (by decide) (by decide +kernel),
    equation_clause hs C47.rel true (by decide) (by decide +kernel),
    equation_clause hs C48.rel false (by decide) (by decide +kernel),
    equation_clause hs C49.rel false (by decide) (by decide +kernel),
    equation_clause hs C50.rel false (by decide) (by decide +kernel),
    equation_clause hs C51.rel false (by decide) (by decide +kernel),
    equation_clause hs C52.rel false (by decide) (by decide +kernel),
    equation_clause hs C53.rel true (by decide) (by decide +kernel),
    equation_clause hs C54.rel false (by decide) (by decide +kernel),
    equation_clause hs C55.rel false (by decide) (by decide +kernel),
    equation_clause hs C56.rel true (by decide) (by decide +kernel),
    equation_clause hs C57.rel true (by decide) (by decide +kernel),
    equation_clause hs C58.rel false (by decide) (by decide +kernel),
    equation_clause hs C59.rel false (by decide) (by decide +kernel),
    equation_clause hs C60.rel true (by decide) (by decide +kernel),
    equation_clause hs C61.rel false (by decide) (by decide +kernel),
    equation_clause hs C62.rel true (by decide) (by decide +kernel),
    equation_clause hs C63.rel true (by decide) (by decide +kernel),
    equation_clause hs C64.rel false (by decide) (by decide +kernel),
    equation_clause hs C65.rel false (by decide) (by decide +kernel),
    equation_clause hs C66.rel true (by decide) (by decide +kernel),
    equation_clause hs C67.rel true (by decide) (by decide +kernel),
    equation_clause hs C68.rel false (by decide) (by decide +kernel),
    equation_clause hs C69.rel false (by decide) (by decide +kernel),
    equation_clause hs C70.rel true (by decide) (by decide +kernel),
    equation_clause hs C71.rel false (by decide) (by decide +kernel),
    equation_clause hs C72.rel true (by decide) (by decide +kernel),
    equation_clause hs C73.rel false (by decide) (by decide +kernel),
    signed_clause hs C74.terms (by
      have h := p.upper_area.1
      norm_num [C74.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    equation_clause hs C75.rel true (by decide) (by decide +kernel),
    equation_clause hs C76.rel true (by decide) (by decide +kernel),
    equation_clause hs C77.rel true (by decide) (by decide +kernel),
    equation_clause hs C78.rel true (by decide) (by decide +kernel),
    equation_clause hs C79.rel true (by decide) (by decide +kernel),
    equation_clause hs C80.rel true (by decide) (by decide +kernel),
    equation_clause hs C81.rel false (by decide) (by decide +kernel),
    equation_clause hs C82.rel true (by decide) (by decide +kernel),
    equation_clause hs C83.rel true (by decide) (by decide +kernel),
    equation_clause hs C84.rel true (by decide) (by decide +kernel),
    equation_clause hs C85.rel false (by decide) (by decide +kernel),
    equation_clause hs C86.rel false (by decide) (by decide +kernel),
    equation_clause hs C87.rel true (by decide) (by decide +kernel),
    equation_clause hs C88.rel true (by decide) (by decide +kernel),
    equation_clause hs C89.rel false (by decide) (by decide +kernel),
    equation_clause hs C90.rel false (by decide) (by decide +kernel),
    equation_clause hs C91.rel false (by decide) (by decide +kernel),
    equation_clause hs C92.rel true (by decide) (by decide +kernel),
    equation_clause hs C93.rel true (by decide) (by decide +kernel),
    equation_clause hs C94.rel true (by decide) (by decide +kernel),
    equation_clause hs C95.rel false (by decide) (by decide +kernel),
    equation_clause hs C96.rel true (by decide) (by decide +kernel),
    equation_clause hs C97.rel true (by decide) (by decide +kernel),
    equation_clause hs C98.rel true (by decide) (by decide +kernel),
    equation_clause hs C99.rel false (by decide) (by decide +kernel),
    equation_clause hs C100.rel true (by decide) (by decide +kernel),
    equation_clause hs C101.rel true (by decide) (by decide +kernel),
    equation_clause hs C102.rel false (by decide) (by decide +kernel),
    equation_clause hs C103.rel true (by decide) (by decide +kernel),
    equation_clause hs C104.rel false (by decide) (by decide +kernel),
    equation_clause hs C105.rel true (by decide) (by decide +kernel),
    equation_clause hs C106.rel false (by decide) (by decide +kernel),
    equation_clause hs C107.rel true (by decide) (by decide +kernel),
    equation_clause hs C108.rel true (by decide) (by decide +kernel),
    equation_clause hs C109.rel false (by decide) (by decide +kernel),
    equation_clause hs C110.rel false (by decide) (by decide +kernel),
    equation_clause hs C111.rel false (by decide) (by decide +kernel),
    equation_clause hs C112.rel true (by decide) (by decide +kernel),
    equation_clause hs C113.rel false (by decide) (by decide +kernel),
    equation_clause hs C114.rel false (by decide) (by decide +kernel),
    equation_clause hs C115.rel false (by decide) (by decide +kernel),
    equation_clause hs C116.rel false (by decide) (by decide +kernel),
    equation_clause hs C117.rel false (by decide) (by decide +kernel),
    equation_clause hs C118.rel false (by decide) (by decide +kernel),
    equation_clause hs C119.rel false (by decide) (by decide +kernel),
    equation_clause hs C120.rel true (by decide) (by decide +kernel),
    equation_clause hs C121.rel true (by decide) (by decide +kernel),
    equation_clause hs C122.rel true (by decide) (by decide +kernel),
    equation_clause hs C123.rel false (by decide) (by decide +kernel),
    equation_clause hs C124.rel false (by decide) (by decide +kernel),
    equation_clause hs C125.rel false (by decide) (by decide +kernel),
    equation_clause hs C126.rel false (by decide) (by decide +kernel),
    equation_clause hs C127.rel true (by decide) (by decide +kernel),
    equation_clause hs C128.rel true (by decide) (by decide +kernel),
    equation_clause hs C129.rel false (by decide) (by decide +kernel),
    equation_clause hs C130.rel true (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (7,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    equation_clause hs C132.rel true (by decide) (by decide +kernel),
    equation_clause hs C133.rel true (by decide) (by decide +kernel),
    equation_clause hs C134.rel true (by decide) (by decide +kernel),
    equation_clause hs C135.rel true (by decide) (by decide +kernel),
    equation_clause hs C136.rel true (by decide) (by decide +kernel),
    equation_clause hs C137.rel false (by decide) (by decide +kernel),
    equation_clause hs C138.rel false (by decide) (by decide +kernel),
    equation_clause hs C139.rel false (by decide) (by decide +kernel),
    equation_clause hs C140.rel true (by decide) (by decide +kernel),
    equation_clause hs C141.rel false (by decide) (by decide +kernel),
    equation_clause hs C142.rel false (by decide) (by decide +kernel),
    equation_clause hs C143.rel true (by decide) (by decide +kernel),
    equation_clause hs C144.rel true (by decide) (by decide +kernel),
    equation_clause hs C145.rel false (by decide) (by decide +kernel),
    equation_clause hs C146.rel true (by decide) (by decide +kernel),
    equation_clause hs C147.rel true (by decide) (by decide +kernel),
    equation_clause hs C148.rel false (by decide) (by decide +kernel),
    equation_clause hs C149.rel false (by decide) (by decide +kernel),
    equation_clause hs C150.rel false (by decide) (by decide +kernel),
    equation_clause hs C151.rel true (by decide) (by decide +kernel),
    equation_clause hs C152.rel false (by decide) (by decide +kernel),
    equation_clause hs C153.rel false (by decide) (by decide +kernel),
    equation_clause hs C154.rel false (by decide) (by decide +kernel),
    equation_clause hs C155.rel true (by decide) (by decide +kernel),
    equation_clause hs C156.rel true (by decide) (by decide +kernel),
    equation_clause hs C157.rel false (by decide) (by decide +kernel),
    equation_clause hs C158.rel false (by decide) (by decide +kernel),
    equation_clause hs C159.rel true (by decide) (by decide +kernel),
    equation_clause hs C160.rel true (by decide) (by decide +kernel),
    equation_clause hs C161.rel true (by decide) (by decide +kernel),
    equation_clause hs C162.rel false (by decide) (by decide +kernel),
    equation_clause hs C163.rel true (by decide) (by decide +kernel),
    equation_clause hs C164.rel false (by decide) (by decide +kernel),
    equation_clause hs C165.rel false (by decide) (by decide +kernel),
    equation_clause hs C166.rel false (by decide) (by decide +kernel),
    equation_clause hs C167.rel true (by decide) (by decide +kernel),
    equation_clause hs C168.rel true (by decide) (by decide +kernel),
    equation_clause hs C169.rel true (by decide) (by decide +kernel),
    equation_clause hs C170.rel true (by decide) (by decide +kernel),
    equation_clause hs C171.rel true (by decide) (by decide +kernel),
    equation_clause hs C172.rel true (by decide) (by decide +kernel),
    equation_clause hs C173.rel false (by decide) (by decide +kernel),
    equation_clause hs C174.rel true (by decide) (by decide +kernel),
    equation_clause hs C175.rel false (by decide) (by decide +kernel),
    equation_clause hs C176.rel false (by decide) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [29, 87, 82], ⟨areaIndex (3,5,6), false, (661127/1000000)⟩⟩, ⟨.polynomial 1, [86, 83, 49], ⟨areaIndex (0,4,5), true, (46641/125000)⟩⟩, ⟨.polynomial 1, [27, 87, 84], ⟨areaIndex (4,5,6), false, (85047/200000)⟩⟩, ⟨.polynomial 2, [58, 53, 47], ⟨areaIndex (3,4,9), true, (100983/250000)⟩⟩, ⟨.polynomial 3, [56, 54, 40], ⟨areaIndex (3,5,9), true, (324981/1000000)⟩⟩, ⟨.polynomial 3, [10, 55, 41], ⟨areaIndex (3,5,7), false, (224249/500000)⟩⟩, ⟨.polynomial 4, [7, 50, 40], ⟨areaIndex (4,7,8), false, (158901/500000)⟩⟩, ⟨.polynomial 5, [102, 90, 97, 96, 33], ⟨areaIndex (0,2,4), true, (108823/500000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (0,2,4), true, (108823/500000)⟩, ⟨areaIndex (4,7,8), false, (158901/500000)⟩, ⟨areaIndex (3,5,7), false, (224249/500000)⟩, ⟨areaIndex (3,5,9), true, (324981/1000000)⟩, ⟨areaIndex (3,4,9), true, (100983/250000)⟩, ⟨areaIndex (4,5,6), false, (85047/200000)⟩, ⟨areaIndex (0,4,5), true, (46641/125000)⟩, ⟨areaIndex (3,5,6), false, (661127/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 6, [103, 89, 100, 96, 35], ⟨areaIndex (0,2,5), true, (311313/1000000)⟩⟩, ⟨.polynomial 7, [104, 88, 99, 97, 42], ⟨areaIndex (0,3,9), true, (360203/1000000)⟩⟩, ⟨.polynomial 8, [99, 92, 98, 95, 35], ⟨areaIndex (0,3,6), true, (85153/500000)⟩⟩, ⟨.polynomial 9, [96, 90, 94, 93, 36], ⟨areaIndex (0,6,9), true, (74021/500000)⟩⟩, ⟨.polynomial 10, [79, 73, 77, 76, 23], ⟨areaIndex (2,5,6), true, (192401/1000000)⟩⟩, ⟨.polynomial 11, [77, 72, 76, 74, 24], ⟨areaIndex (2,6,8), true, (64537/500000)⟩⟩, ⟨.polynomial 12, [102, 68, 100, 72, 44], ⟨areaIndex (3,5,8), true, (124473/1000000)⟩⟩, ⟨.polynomial 13, [101, 11, 5, 69, 45], ⟨areaIndex (3,8,9), true, (119477/1000000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (3,8,9), true, (119477/1000000)⟩, ⟨areaIndex (3,5,8), true, (124473/1000000)⟩, ⟨areaIndex (2,6,8), true, (64537/500000)⟩, ⟨areaIndex (2,5,6), true, (192401/1000000)⟩, ⟨areaIndex (0,6,9), true, (74021/500000)⟩, ⟨areaIndex (0,3,6), true, (85153/500000)⟩, ⟨areaIndex (0,3,9), true, (360203/1000000)⟩, ⟨areaIndex (0,2,5), true, (311313/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 14, [90, 70, 87, 74, 22], ⟨areaIndex (2,3,4), true, (6997/50000)⟩⟩, ⟨.polynomial 15, [90, 2, 88, 70, 33], ⟨areaIndex (3,1,8), true, (150827/1000000)⟩⟩, ⟨.polynomial 16, [107, 61, 101, 72, 26], ⟨areaIndex (0,4,8), true, (264023/1000000)⟩⟩, ⟨.polynomial 17, [2, 66, 89, 73, 29], ⟨areaIndex (2,4,8), true, (133563/1000000)⟩⟩, ⟨.polynomial 18, [11, 61, 101, 87, 41], ⟨areaIndex (2,5,7), true, (30793/200000)⟩⟩, ⟨.polynomial 19, [109, 62, 102, 74, 15], ⟨areaIndex (0,5,1), true, (4734/15625)⟩⟩, ⟨.polynomial 19, [110, 63, 103, 75, 43], ⟨areaIndex (3,5,7), true, (223773/1000000)⟩⟩, ⟨.polynomial 20, [21, 64, 104, 72, 44], ⟨areaIndex (4,5,7), true, (49937/500000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (4,5,7), true, (49937/500000)⟩, ⟨areaIndex (3,5,7), true, (223773/1000000)⟩, ⟨areaIndex (0,5,1), true, (4734/15625)⟩, ⟨areaIndex (2,5,7), true, (30793/200000)⟩, ⟨areaIndex (2,4,8), true, (133563/1000000)⟩, ⟨areaIndex (0,4,8), true, (264023/1000000)⟩, ⟨areaIndex (3,1,8), true, (150827/1000000)⟩, ⟨areaIndex (2,3,4), true, (6997/50000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 21, [105, 64, 104, 65, 45], ⟨areaIndex (5,7,8), true, (76561/500000)⟩⟩, ⟨.polynomial 22, [98, 64, 87, 78, 38], ⟨areaIndex (3,1,9), true, (289743/1000000)⟩⟩, ⟨.polynomial 23, [83, 68, 77, 75, 33], ⟨areaIndex (4,1,6), true, (194361/1000000)⟩⟩, ⟨.polynomial 24, [112, 69, 109, 0, 24], ⟨areaIndex (0,1,6), true, (4141/40000)⟩⟩, ⟨.polynomial 25, [118, 71, 111, 87, 42], ⟨areaIndex (0,8,9), true, (38687/100000)⟩⟩, ⟨.polynomial 26, [112, 63, 0, 73, 30], ⟨areaIndex (0,7,9), true, (49881/250000)⟩⟩, ⟨.polynomial 27, [98, 64, 89, 74, 31], ⟨areaIndex (2,7,9), true, (70353/500000)⟩⟩, ⟨.polynomial 28, [27, 65, 15, 75, 32], ⟨areaIndex (3,7,9), true, (96619/1000000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (3,7,9), true, (96619/1000000)⟩, ⟨areaIndex (2,7,9), true, (70353/500000)⟩, ⟨areaIndex (0,7,9), true, (49881/250000)⟩, ⟨areaIndex (0,8,9), true, (38687/100000)⟩, ⟨areaIndex (0,1,6), true, (4141/40000)⟩, ⟨areaIndex (4,1,6), true, (194361/1000000)⟩, ⟨areaIndex (3,1,9), true, (289743/1000000)⟩, ⟨areaIndex (5,7,8), true, (76561/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 29, [105, 117, 83, 24, 96, 121, 56], ⟨areaIndex (2,3,6), true, (14359/125000)⟩⟩, ⟨.polynomial 30, [86, 118, 75, 122, 84, 31, 32], ⟨areaIndex (0,4,1), true, (79829/250000)⟩⟩, ⟨.polynomial 31, [78, 122, 2, 32, 30, 115, 53], ⟨areaIndex (3,4,7), true, (129201/500000)⟩⟩, ⟨.polynomial 32, [69, 33, 78, 116, 79, 115, 54], ⟨areaIndex (4,7,8), true, (100857/500000)⟩⟩, ⟨.polynomial 32, [70, 34, 79, 117, 80, 116, 29], ⟨areaIndex (0,5,9), true, (5433/15625)⟩⟩, ⟨.polynomial 33, [1, 114, 71, 3, 81, 115, 38], ⟨areaIndex (0,1,7), true, (73841/500000)⟩⟩, ⟨.polynomial 34, [85, 27, 23, 123, 92, 120, 48], ⟨areaIndex (0,6,8), true, (66923/500000)⟩⟩, ⟨.polynomial 35, [103, 9, 100, 1, 101, 115, 71], ⟨areaIndex (1,6,9), true, (8017/62500)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (1,6,9), true, (8017/62500)⟩, ⟨areaIndex (0,6,8), true, (66923/500000)⟩, ⟨areaIndex (0,1,7), true, (73841/500000)⟩, ⟨areaIndex (0,5,9), true, (5433/15625)⟩, ⟨areaIndex (4,7,8), true, (100857/500000)⟩, ⟨areaIndex (3,4,7), true, (129201/500000)⟩, ⟨areaIndex (0,4,1), true, (79829/250000)⟩, ⟨areaIndex (2,3,6), true, (14359/125000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 36, [97, 28, 91, 123, 96, 117, 66], ⟨areaIndex (4,1,6), true, (202351/1000000)⟩⟩, ⟨.polynomial 37, [129, 103, 36, 135, 4, 114, 54], ⟨areaIndex (0,3,9), true, (417467/1000000)⟩⟩, ⟨.polynomial 38, [131, 103, 38, 135, 125, 9, 68], ⟨areaIndex (2,4,6), true, (193033/1000000)⟩⟩, ⟨.polynomial 39, [7, 104, 77, 0, 87, 29, 44], ⟨areaIndex (2,6,7), true, (19339/200000)⟩⟩, ⟨.polynomial 40, [129, 13, 120, 112, 128, 105, 75], ⟨areaIndex (4,6,7), true, (164409/1000000)⟩⟩, ⟨.polynomial 41, [121, 104, 120, 106, 6, 14, 76], ⟨areaIndex (6,7,8), true, (160459/1000000)⟩⟩, ⟨.polynomial 42, [88, 15, 84, 108, 87, 107, 58], ⟨areaIndex (1,6,7), true, (23279/200000)⟩⟩, ⟨.polynomial 43, [45, 98, 129, 104, 132, 100, 75], ⟨areaIndex (4,5,6), true, (245169/1000000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (4,5,6), true, (245169/1000000)⟩, ⟨areaIndex (1,6,7), true, (23279/200000)⟩, ⟨areaIndex (6,7,8), true, (160459/1000000)⟩, ⟨areaIndex (4,6,7), true, (164409/1000000)⟩, ⟨areaIndex (2,6,7), true, (19339/200000)⟩, ⟨areaIndex (2,4,6), true, (193033/1000000)⟩, ⟨areaIndex (0,3,9), true, (417467/1000000)⟩, ⟨areaIndex (4,1,6), true, (202351/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 44, [26, 16, 89, 6, 129, 22, 53], ⟨areaIndex (0,1,7), true, (149793/1000000)⟩⟩, ⟨.polynomial 45, [123, 95, 116, 14, 122, 25, 56], ⟨areaIndex (2,4,7), true, (272313/1000000)⟩⟩, ⟨.polynomial 46, [35, 22, 130, 101, 136, 92, 79], ⟨areaIndex (1,6,8), true, (57339/500000)⟩⟩, ⟨.polynomial 47, [146, 89, 125, 127, 139, 7, 84], ⟨areaIndex (3,6,7), true, (161121/1000000)⟩⟩, ⟨.polynomial 48, [126, 12, 105, 113, 125, 89, 65], ⟨areaIndex (3,6,9), true, (56171/250000)⟩⟩, ⟨.polynomial 49, [93, 114, 116, 90, 119, 13, 66], ⟨areaIndex (6,8,9), true, (104603/500000)⟩⟩, ⟨.polynomial 50, [142, 88, 39, 24, 140, 90, 74], ⟨areaIndex (3,7,9), true, (120739/1000000)⟩⟩, ⟨.polynomial 51, [129, 90, 122, 0, 128, 91, 62], ⟨areaIndex (2,7,9), true, (15727/100000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (2,7,9), true, (15727/100000)⟩, ⟨areaIndex (3,7,9), true, (120739/1000000)⟩, ⟨areaIndex (6,8,9), true, (104603/500000)⟩, ⟨areaIndex (3,6,9), true, (56171/250000)⟩, ⟨areaIndex (3,6,7), true, (161121/1000000)⟩, ⟨areaIndex (1,6,8), true, (57339/500000)⟩, ⟨areaIndex (2,4,7), true, (272313/1000000)⟩, ⟨areaIndex (0,1,7), true, (149793/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 52, [149, 132, 12], ⟨areaIndex (0,2,7), true, (56539/200000)⟩⟩, ⟨.polynomial 53, [46, 29, 108], ⟨areaIndex (0,3,1), true, (366831/1000000)⟩⟩, ⟨.polynomial 54, [47, 134, 6], ⟨areaIndex (0,3,7), true, (424427/1000000)⟩⟩, ⟨.polynomial 55, [48, 47, 6], ⟨areaIndex (0,3,9), true, (67879/125000)⟩⟩, ⟨.polynomial 56, [145, 142, 12], ⟨areaIndex (0,4,5), true, (431169/1000000)⟩⟩, ⟨.polynomial 57, [146, 33, 20], ⟨areaIndex (0,4,1), true, (99719/250000)⟩⟩, ⟨.polynomial 58, [147, 138, 17], ⟨areaIndex (0,4,7), true, (350409/1000000)⟩⟩, ⟨.polynomial 59, [85, 33, 107], ⟨areaIndex (0,4,7), false, (497481/1000000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (0,4,7), false, (497481/1000000)⟩, ⟨areaIndex (0,4,7), true, (350409/1000000)⟩, ⟨areaIndex (0,4,1), true, (99719/250000)⟩, ⟨areaIndex (0,4,5), true, (431169/1000000)⟩, ⟨areaIndex (0,3,9), true, (67879/125000)⟩, ⟨areaIndex (0,3,7), true, (424427/1000000)⟩, ⟨areaIndex (0,3,1), true, (366831/1000000)⟩, ⟨areaIndex (0,2,7), true, (56539/200000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 60, [145, 15, 105], ⟨areaIndex (0,5,1), true, (335793/1000000)⟩⟩, ⟨.polynomial 61, [141, 26, 19], ⟨areaIndex (0,7,8), true, (77461/200000)⟩⟩, ⟨.polynomial 62, [27, 54, 12], ⟨areaIndex (0,8,9), true, (245547/500000)⟩⟩, ⟨.polynomial 63, [34, 131, 118], ⟨areaIndex (2,3,1), true, (37609/125000)⟩⟩, ⟨.polynomial 64, [18, 12, 112], ⟨areaIndex (2,4,9), true, (522583/1000000)⟩⟩, ⟨.polynomial 65, [48, 13, 105], ⟨areaIndex (2,5,9), true, (80847/200000)⟩⟩, ⟨.polynomial 66, [134, 56, 19], ⟨areaIndex (2,1,8), true, (21047/62500)⟩⟩, ⟨.polynomial 67, [135, 132, 31], ⟨areaIndex (2,1,9), true, (9821/31250)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (2,1,9), true, (9821/31250)⟩, ⟨areaIndex (2,1,8), true, (21047/62500)⟩, ⟨areaIndex (2,5,9), true, (80847/200000)⟩, ⟨areaIndex (2,4,9), true, (522583/1000000)⟩, ⟨areaIndex (2,3,1), true, (37609/125000)⟩, ⟨areaIndex (0,8,9), true, (245547/500000)⟩, ⟨areaIndex (0,7,8), true, (77461/200000)⟩, ⟨areaIndex (0,5,1), true, (335793/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 68, [37, 17, 116], ⟨areaIndex (3,4,9), true, (472141/1000000)⟩⟩, ⟨.polynomial 69, [50, 18, 109], ⟨areaIndex (3,5,9), true, (54689/125000)⟩⟩, ⟨.polynomial 70, [50, 120, 115], ⟨areaIndex (4,5,1), true, (142937/500000)⟩⟩, ⟨.polynomial 71, [39, 119, 109], ⟨areaIndex (4,8,9), true, (193857/500000)⟩⟩, ⟨.polynomial 72, [117, 114, 29], ⟨areaIndex (5,1,6), true, (60479/200000)⟩⟩, ⟨.polynomial 73, [52, 113, 111], ⟨areaIndex (5,8,9), true, (169561/500000)⟩⟩, ⟨.polynomial 74, [3], ⟨areaIndex (3,4,1), false, (357063/500000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [111, 35, 155, 172, 156, 7, 114], ⟨areaIndex (1,6,9), true, (5533/40000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (1,6,9), true, (5533/40000)⟩, ⟨areaIndex (3,4,1), false, (357063/500000)⟩, ⟨areaIndex (5,8,9), true, (169561/500000)⟩, ⟨areaIndex (5,1,6), true, (60479/200000)⟩, ⟨areaIndex (4,8,9), true, (193857/500000)⟩, ⟨areaIndex (4,5,1), true, (142937/500000)⟩, ⟨areaIndex (3,5,9), true, (54689/125000)⟩, ⟨areaIndex (3,4,9), true, (472141/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [111, 141, 68, 173, 168, 154, 6], ⟨areaIndex (3,5,6), true, (76407/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [112, 142, 69, 174, 22, 153, 26], ⟨areaIndex (3,6,7), true, (191213/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,8, true⟩, [113, 143, 70, 175, 162, 148, 4], ⟨areaIndex (5,6,8), true, (42479/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 7,8, true⟩, [114, 144, 71, 176, 17, 143, 117], ⟨areaIndex (6,7,8), true, (47337/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [113, 3, 166, 73, 26, 19], ⟨areaIndex (0,1,6), true, (107779/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [113, 136, 0, 74, 168, 12, 130], ⟨areaIndex (4,6,9), true, (188419/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [114, 137, 1, 75, 56, 31, 121], ⟨areaIndex (6,7,9), true, (114237/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,1, true⟩, [112, 39, 169, 172, 25, 22], ⟨areaIndex (0,1,6), true, (5589/50000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (0,1,6), true, (5589/50000)⟩, ⟨areaIndex (6,7,9), true, (114237/1000000)⟩, ⟨areaIndex (4,6,9), true, (188419/500000)⟩, ⟨areaIndex (0,1,6), true, (107779/1000000)⟩, ⟨areaIndex (6,7,8), true, (47337/250000)⟩, ⟨areaIndex (5,6,8), true, (42479/125000)⟩, ⟨areaIndex (3,6,7), true, (191213/1000000)⟩, ⟨areaIndex (3,5,6), true, (76407/200000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 3,5, true⟩, [113, 40, 170, 173, 117, 146], ⟨areaIndex (3,5,6), false, (113217/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,8, false⟩, [113, 48, 1, 174, 180, 69, 18], ⟨areaIndex (2,6,8), true, (76303/500000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 0,2, false⟩, [26, 45, 166, 175, 82, 33], ⟨areaIndex (0,2,6), true, (46767/500000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 0,9, true⟩, [27, 46, 167, 176, 174, 61], ⟨areaIndex (0,6,9), true, (41759/250000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 3,9, true⟩, [28, 47, 168, 177, 118, 19, 37], ⟨areaIndex (3,6,9), false, (193433/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 3,9, false⟩, [115, 137, 63, 30, 33, 101], ⟨areaIndex (3,7,9), false, (5589/25000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 4,8, true⟩, [116, 138, 64, 31, 75, 18], ⟨areaIndex (4,7,8), true, (50763/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,8, false⟩, [116, 136, 46, 176, 181, 80, 77], ⟨areaIndex (3,7,8), true, (25563/200000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (3,7,8), true, (25563/200000)⟩, ⟨areaIndex (4,7,8), true, (50763/250000)⟩, ⟨areaIndex (3,7,9), false, (5589/25000)⟩, ⟨areaIndex (3,6,9), false, (193433/500000)⟩, ⟨areaIndex (0,6,9), true, (41759/250000)⟩, ⟨areaIndex (0,2,6), true, (46767/500000)⟩, ⟨areaIndex (2,6,8), true, (76303/500000)⟩, ⟨areaIndex (3,5,6), false, (113217/200000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,5, false⟩, [117, 137, 47, 177, 35, 21], ⟨areaIndex (4,5,7), true, (13727/125000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [115, 46, 58, 9, 192, 29, 168], ⟨areaIndex (2,3,6), true, (65907/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [111, 21, 162, 85, 169, 83, 80], ⟨areaIndex (3,6,8), true, (346/3125)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [110, 19, 160, 163, 168, 30], ⟨areaIndex (2,4,6), true, (208981/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,5, false⟩, [111, 20, 161, 164, 167, 30], ⟨areaIndex (2,5,6), true, (43433/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [112, 21, 162, 165, 84, 158, 28], ⟨areaIndex (3,4,6), true, (138131/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,5, false⟩, [113, 22, 163, 166, 176, 155, 28], ⟨areaIndex (3,5,6), true, (191827/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,1, true⟩, [114, 23, 164, 167, 116, 142], ⟨areaIndex (5,1,6), false, (461007/1000000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (5,1,6), false, (461007/1000000)⟩, ⟨areaIndex (3,5,6), true, (191827/500000)⟩, ⟨areaIndex (3,4,6), true, (138131/500000)⟩, ⟨areaIndex (2,5,6), true, (43433/200000)⟩, ⟨areaIndex (2,4,6), true, (208981/1000000)⟩, ⟨areaIndex (3,6,8), true, (346/3125)⟩, ⟨areaIndex (2,3,6), true, (65907/500000)⟩, ⟨areaIndex (4,5,7), true, (13727/125000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 2,1, true⟩, [109, 140, 49, 81, 36, 171, 32], ⟨areaIndex (2,1,7), true, (190203/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [110, 141, 50, 82, 156, 28, 25], ⟨areaIndex (1,6,7), true, (14883/100000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,4, true⟩, [107, 140, 150, 11, 87, 128], ⟨areaIndex (0,4,7), false, (449603/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,8, true⟩, [108, 141, 151, 12, 130, 124], ⟨areaIndex (0,7,8), false, (82117/125000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,9, true⟩, [109, 142, 152, 13, 191, 41], ⟨areaIndex (0,7,9), true, (54691/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,4, true⟩, [110, 143, 153, 14, 89, 123], ⟨areaIndex (2,4,7), false, (121783/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,5, true⟩, [111, 144, 154, 15, 180, 176, 122], ⟨areaIndex (2,5,7), false, (303483/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,6, true⟩, [112, 145, 155, 16, 11, 21, 172], ⟨areaIndex (2,6,7), true, (31353/250000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (2,6,7), true, (31353/250000)⟩, ⟨areaIndex (2,5,7), false, (303483/1000000)⟩, ⟨areaIndex (2,4,7), false, (121783/250000)⟩, ⟨areaIndex (0,7,9), true, (54691/250000)⟩, ⟨areaIndex (0,7,8), false, (82117/125000)⟩, ⟨areaIndex (0,4,7), false, (449603/1000000)⟩, ⟨areaIndex (1,6,7), true, (14883/100000)⟩, ⟨areaIndex (2,1,7), true, (190203/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 2,9, true⟩, [113, 146, 156, 17, 43, 171], ⟨areaIndex (2,7,9), true, (159249/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,4, true⟩, [114, 147, 157, 18, 167, 121], ⟨areaIndex (3,4,7), false, (49523/125000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,5, true⟩, [115, 148, 158, 19, 172, 99, 119], ⟨areaIndex (3,5,7), false, (349049/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,3, false⟩, [11, 9, 153, 156, 189, 47, 17], ⟨areaIndex (2,3,7), true, (2049/10000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,4, false⟩, [12, 10, 154, 157, 186, 185, 16], ⟨areaIndex (2,4,7), true, (1793/6250)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,5, false⟩, [13, 11, 155, 158, 184, 16], ⟨areaIndex (2,5,7), true, (183811/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,5, false⟩, [14, 12, 156, 159, 171, 15], ⟨areaIndex (3,5,7), true, (224773/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 5,8, true⟩, [15, 13, 157, 160, 159, 36], ⟨areaIndex (5,7,8), true, (162103/1000000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (5,7,8), true, (162103/1000000)⟩, ⟨areaIndex (3,5,7), true, (224773/1000000)⟩, ⟨areaIndex (2,5,7), true, (183811/1000000)⟩, ⟨areaIndex (2,4,7), true, (1793/6250)⟩, ⟨areaIndex (2,3,7), true, (2049/10000)⟩, ⟨areaIndex (3,5,7), false, (349049/1000000)⟩, ⟨areaIndex (3,4,7), false, (49523/125000)⟩, ⟨areaIndex (2,7,9), true, (159249/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [120, 154, 156, 0, 173, 102, 94], ⟨areaIndex (3,1,7), true, (70713/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [121, 155, 157, 1, 44, 70, 41], ⟨areaIndex (1,6,7), true, (75727/500000)⟩⟩, ⟨.polynomial 75, [31, 198, 10], ⟨areaIndex (0,2,7), true, (155973/500000)⟩⟩, ⟨.polynomial 76, [112, 35, 174], ⟨areaIndex (0,3,1), true, (187543/500000)⟩⟩, ⟨.polynomial 77, [113, 200, 42], ⟨areaIndex (0,3,7), true, (454519/1000000)⟩⟩, ⟨.polynomial 78, [114, 33, 72], ⟨areaIndex (0,3,9), true, (281013/500000)⟩⟩, ⟨.polynomial 79, [19, 211, 202], ⟨areaIndex (4,6,7), false, (263603/1000000)⟩⟩, ⟨.polynomial 80, [208, 18, 163], ⟨areaIndex (0,5,9), true, (101191/250000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (0,5,9), true, (101191/250000)⟩, ⟨areaIndex (4,6,7), false, (263603/1000000)⟩, ⟨areaIndex (0,3,9), true, (281013/500000)⟩, ⟨areaIndex (0,3,7), true, (454519/1000000)⟩, ⟨areaIndex (0,3,1), true, (187543/500000)⟩, ⟨areaIndex (0,2,7), true, (155973/500000)⟩, ⟨areaIndex (1,6,7), true, (75727/500000)⟩, ⟨areaIndex (3,1,7), true, (70713/250000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 81, [204, 89, 44], ⟨areaIndex (0,7,8), true, (208097/500000)⟩⟩, ⟨.polynomial 82, [31, 193, 180], ⟨areaIndex (2,3,1), true, (158907/500000)⟩⟩, ⟨.polynomial 83, [13, 17, 174], ⟨areaIndex (2,4,9), true, (539129/1000000)⟩⟩, ⟨.polynomial 84, [13, 18, 167], ⟨areaIndex (2,5,9), true, (21803/50000)⟩⟩, ⟨.polynomial 85, [196, 42, 81], ⟨areaIndex (2,1,8), true, (90071/250000)⟩⟩, ⟨.polynomial 86, [197, 194, 53], ⟨areaIndex (2,1,9), true, (12973/40000)⟩⟩, ⟨.polynomial 87, [37, 180, 175], ⟨areaIndex (4,5,1), true, (36977/125000)⟩⟩, ⟨.polynomial 4, [40, 179, 169], ⟨areaIndex (4,8,9), true, (97263/250000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (4,8,9), true, (97263/250000)⟩, ⟨areaIndex (4,5,1), true, (36977/125000)⟩, ⟨areaIndex (2,1,9), true, (12973/40000)⟩, ⟨areaIndex (2,1,8), true, (90071/250000)⟩, ⟨areaIndex (2,5,9), true, (21803/50000)⟩, ⟨areaIndex (2,4,9), true, (539129/1000000)⟩, ⟨areaIndex (2,3,1), true, (158907/500000)⟩, ⟨areaIndex (0,7,8), true, (208097/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 88, [177, 174, 14], ⟨areaIndex (5,1,6), true, (168727/500000)⟩⟩, ⟨.polynomial 89, [175, 173, 50], ⟨areaIndex (5,6,9), true, (300237/1000000)⟩⟩, ⟨.polynomial 90, [227, 214, 13, 223, 31], ⟨areaIndex (0,3,6), true, (5451/31250)⟩⟩, ⟨.polynomial 91, [224, 30, 222, 215, 32], ⟨areaIndex (0,6,9), true, (47201/250000)⟩⟩, ⟨.polynomial 92, [214, 6, 10, 8, 153], ⟨areaIndex (2,3,9), true, (8689/31250)⟩⟩, ⟨.polynomial 93, [210, 202, 10, 205, 152], ⟨areaIndex (2,4,6), true, (212253/1000000)⟩⟩, ⟨.polynomial 10, [209, 203, 10, 206, 153], ⟨areaIndex (2,5,6), true, (223459/1000000)⟩⟩, ⟨.polynomial 13, [229, 70, 17, 197, 173], ⟨areaIndex (3,8,9), true, (79229/500000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (3,8,9), true, (79229/500000)⟩, ⟨areaIndex (2,5,6), true, (223459/1000000)⟩, ⟨areaIndex (2,4,6), true, (212253/1000000)⟩, ⟨areaIndex (2,3,9), true, (8689/31250)⟩, ⟨areaIndex (0,6,9), true, (47201/250000)⟩, ⟨areaIndex (0,3,6), true, (5451/31250)⟩, ⟨areaIndex (5,6,9), true, (300237/1000000)⟩, ⟨areaIndex (5,1,6), true, (168727/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 94, [20, 129, 230, 197, 173], ⟨areaIndex (3,1,8), true, (80731/500000)⟩⟩, ⟨.polynomial 95, [216, 72, 4, 199, 149], ⟨areaIndex (2,3,4), true, (29283/200000)⟩⟩, ⟨.polynomial 96, [204, 1, 200, 199, 67], ⟨areaIndex (3,5,8), true, (16213/125000)⟩⟩, ⟨.polynomial 97, [200, 48, 0, 198, 58], ⟨areaIndex (3,1,8), true, (82099/500000)⟩⟩, ⟨.polynomial 16, [237, 12, 231, 202, 156], ⟨areaIndex (0,4,8), true, (65863/200000)⟩⟩, ⟨.polynomial 98, [3, 13, 18, 203, 157], ⟨areaIndex (2,4,8), true, (81723/500000)⟩⟩, ⟨.polynomial 19, [238, 191, 231, 203, 35], ⟨areaIndex (0,5,1), true, (194649/500000)⟩⟩, ⟨.polynomial 20, [90, 192, 232, 16, 172], ⟨areaIndex (4,5,7), true, (111339/1000000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (4,5,7), true, (111339/1000000)⟩, ⟨areaIndex (0,5,1), true, (194649/500000)⟩, ⟨areaIndex (2,4,8), true, (81723/500000)⟩, ⟨areaIndex (0,4,8), true, (65863/200000)⟩, ⟨areaIndex (3,1,8), true, (82099/500000)⟩, ⟨areaIndex (3,5,8), true, (16213/125000)⟩, ⟨areaIndex (2,3,4), true, (29283/200000)⟩, ⟨areaIndex (3,1,8), true, (80731/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 99, [219, 190, 9, 193, 48], ⟨areaIndex (2,5,7), true, (185081/1000000)⟩⟩, ⟨.polynomial 22, [23, 192, 19, 206, 166], ⟨areaIndex (3,1,9), true, (6721/20000)⟩⟩, ⟨.polynomial 23, [211, 17, 205, 19, 161], ⟨areaIndex (4,1,6), true, (230511/1000000)⟩⟩, ⟨.polynomial 100, [240, 43, 231, 13, 28], ⟨areaIndex (0,2,6), true, (119129/1000000)⟩⟩, ⟨.polynomial 101, [241, 34, 232, 1, 29], ⟨areaIndex (0,1,6), true, (67379/500000)⟩⟩, ⟨.polynomial 102, [34, 198, 238, 52, 46], ⟨areaIndex (0,1,7), true, (42433/200000)⟩⟩, ⟨.polynomial 103, [95, 192, 29, 202, 151], ⟨areaIndex (0,7,9), true, (112167/500000)⟩⟩, ⟨.polynomial 104, [54, 203, 46, 205, 49], ⟨areaIndex (1,7,9), true, (103027/1000000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (1,7,9), true, (103027/1000000)⟩, ⟨areaIndex (0,7,9), true, (112167/500000)⟩, ⟨areaIndex (0,1,7), true, (42433/200000)⟩, ⟨areaIndex (0,1,6), true, (67379/500000)⟩, ⟨areaIndex (0,2,6), true, (119129/1000000)⟩, ⟨areaIndex (4,1,6), true, (230511/1000000)⟩, ⟨areaIndex (3,1,9), true, (6721/20000)⟩, ⟨areaIndex (2,5,7), true, (185081/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 105, [55, 198, 48, 201, 49], ⟨areaIndex (1,6,7), true, (155003/1000000)⟩⟩, ⟨.polynomial 27, [30, 195, 220, 205, 162], ⟨areaIndex (2,7,9), true, (2536/15625)⟩⟩, ⟨.polynomial 106, [64, 34, 223, 250, 21, 244, 195], ⟨areaIndex (3,6,9), true, (46137/200000)⟩⟩, ⟨.polynomial 107, [227, 35, 224, 12, 29, 245, 196], ⟨areaIndex (1,6,9), true, (3261/20000)⟩⟩, ⟨.polynomial 31, [208, 252, 109, 103, 91, 245, 183], ⟨areaIndex (3,4,7), true, (149601/500000)⟩⟩, ⟨.polynomial 31, [209, 253, 110, 104, 92, 246, 51], ⟨areaIndex (0,5,9), true, (206861/500000)⟩⟩, ⟨.polynomial 108, [220, 0, 30, 254, 22, 105, 174], ⟨areaIndex (0,5,8), true, (298367/500000)⟩⟩, ⟨.polynomial 32, [201, 106, 31, 248, 211, 0, 186], ⟨areaIndex (4,7,8), true, (120273/500000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (4,7,8), true, (120273/500000)⟩, ⟨areaIndex (0,5,8), true, (298367/500000)⟩, ⟨areaIndex (0,5,9), true, (206861/500000)⟩, ⟨areaIndex (3,4,7), true, (149601/500000)⟩, ⟨areaIndex (1,6,9), true, (3261/20000)⟩, ⟨areaIndex (3,6,9), true, (46137/200000)⟩, ⟨areaIndex (2,7,9), true, (2536/15625)⟩, ⟨areaIndex (1,6,7), true, (155003/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 32, [161, 187, 202, 107, 32, 249, 1], ⟨areaIndex (4,7,9), false, (40981/250000)⟩⟩, ⟨.polynomial 109, [1, 30, 73, 254, 223, 245, 55], ⟨areaIndex (0,6,8), true, (157741/1000000)⟩⟩, ⟨.polynomial 110, [228, 37, 35, 241, 223, 20, 91], ⟨areaIndex (2,5,8), true, (282857/1000000)⟩⟩, ⟨.polynomial 111, [110, 232, 253, 40, 256, 39, 202], ⟨areaIndex (4,5,6), true, (274659/1000000)⟩⟩, ⟨.polynomial 40, [257, 10, 248, 41, 109, 233, 203], ⟨areaIndex (4,6,7), true, (102711/500000)⟩⟩, ⟨.polynomial 112, [258, 52, 249, 230, 110, 224, 46], ⟨areaIndex (0,3,1), true, (49851/125000)⟩⟩, ⟨.polynomial 113, [191, 95, 25, 20, 38, 0, 257], ⟨areaIndex (3,1,8), false, (126351/250000)⟩⟩, ⟨.polynomial 114, [25, 21, 39, 45, 44, 27, 96], ⟨areaIndex (2,8,9), true, (187009/500000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (2,8,9), true, (187009/500000)⟩, ⟨areaIndex (3,1,8), false, (126351/250000)⟩, ⟨areaIndex (0,3,1), true, (49851/125000)⟩, ⟨areaIndex (4,6,7), true, (102711/500000)⟩, ⟨areaIndex (4,5,6), true, (274659/1000000)⟩, ⟨areaIndex (2,5,8), true, (282857/1000000)⟩, ⟨areaIndex (0,6,8), true, (157741/1000000)⟩, ⟨areaIndex (4,7,9), false, (40981/250000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 45, [250, 222, 243, 11, 46, 24, 183], ⟨areaIndex (2,4,7), true, (62923/200000)⟩⟩, ⟨.polynomial 115, [44, 221, 1, 223, 43, 9, 67], ⟨areaIndex (1,8,9), true, (300339/1000000)⟩⟩, ⟨.polynomial 116, [231, 10, 30, 26, 31, 224, 64], ⟨areaIndex (5,1,8), true, (130039/250000)⟩⟩, ⟨.polynomial 117, [80, 223, 35, 6, 16, 11, 65], ⟨areaIndex (6,8,9), true, (248213/1000000)⟩⟩, ⟨.polynomial 118, [234, 216, 44, 61, 36, 28, 188], ⟨areaIndex (5,7,8), true, (21697/125000)⟩⟩, ⟨.polynomial 119, [270, 17, 108, 24, 264, 232, 207], ⟨areaIndex (4,1,6), true, (12049/50000)⟩⟩, ⟨.polynomial 46, [35, 25, 15, 233, 268, 45, 211], ⟨areaIndex (1,6,8), true, (135267/1000000)⟩⟩, ⟨.polynomial 120, [278, 97, 37, 43, 272, 244, 90], ⟨areaIndex (0,2,4), true, (255501/1000000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (0,2,4), true, (255501/1000000)⟩, ⟨areaIndex (1,6,8), true, (135267/1000000)⟩, ⟨areaIndex (4,1,6), true, (12049/50000)⟩, ⟨areaIndex (5,7,8), true, (21697/125000)⟩, ⟨areaIndex (6,8,9), true, (248213/1000000)⟩, ⟨areaIndex (5,1,8), true, (130039/250000)⟩, ⟨areaIndex (1,8,9), true, (300339/1000000)⟩, ⟨areaIndex (2,4,7), true, (62923/200000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 121, [279, 4, 255, 44, 270, 245, 91], ⟨areaIndex (0,2,8), true, (1347/10000)⟩⟩, ⟨.polynomial 48, [259, 21, 238, 246, 55, 47, 198], ⟨areaIndex (3,6,9), true, (257927/1000000)⟩⟩, ⟨.polynomial 49, [7, 247, 53, 48, 15, 22, 199], ⟨areaIndex (6,8,9), true, (255559/1000000)⟩⟩, ⟨.polynomial 122, [85, 221, 101, 91, 1, 19, 195], ⟨areaIndex (6,7,8), true, (51849/250000)⟩⟩, ⟨.polynomial 50, [276, 222, 41, 29, 274, 224, 208], ⟨areaIndex (3,7,9), true, (5027/40000)⟩⟩, ⟨.polynomial 123, [43, 223, 243, 27, 260, 233, 95], ⟨areaIndex (2,4,8), true, (167113/1000000)⟩⟩, ⟨.polynomial 51, [264, 30, 257, 1, 60, 226, 197], ⟨areaIndex (2,7,9), true, (42141/250000)⟩⟩, ⟨.polynomial 124, [279, 272, 76], ⟨areaIndex (0,3,7), true, (29657/62500)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (0,3,7), true, (29657/62500)⟩, ⟨areaIndex (2,7,9), true, (42141/250000)⟩, ⟨areaIndex (2,4,8), true, (167113/1000000)⟩, ⟨areaIndex (3,7,9), true, (5027/40000)⟩, ⟨areaIndex (6,7,8), true, (51849/250000)⟩, ⟨areaIndex (6,8,9), true, (255559/1000000)⟩, ⟨areaIndex (3,6,9), true, (257927/1000000)⟩, ⟨areaIndex (0,2,8), true, (1347/10000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 55, [53, 52, 6], ⟨areaIndex (0,3,9), true, (621163/1000000)⟩⟩, ⟨.polynomial 56, [278, 275, 21], ⟨areaIndex (0,4,5), true, (460659/1000000)⟩⟩, ⟨.polynomial 125, [0, 45, 197], ⟨areaIndex (0,5,8), true, (120251/200000)⟩⟩, ⟨.polynomial 57, [280, 38, 13], ⟨areaIndex (0,4,1), true, (234369/500000)⟩⟩, ⟨.polynomial 58, [281, 272, 23], ⟨areaIndex (0,4,7), true, (195711/500000)⟩⟩, ⟨.polynomial 126, [0, 89, 190], ⟨areaIndex (0,4,8), false, (145829/250000)⟩⟩, ⟨.polynomial 59, [1, 220, 242], ⟨areaIndex (0,7,9), false, (305583/1000000)⟩⟩, ⟨.polynomial 59, [2, 40, 243], ⟨areaIndex (0,4,9), true, (177189/250000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (0,4,9), true, (177189/250000)⟩, ⟨areaIndex (0,7,9), false, (305583/1000000)⟩, ⟨areaIndex (0,4,8), false, (145829/250000)⟩, ⟨areaIndex (0,4,7), true, (195711/500000)⟩, ⟨areaIndex (0,4,1), true, (234369/500000)⟩, ⟨areaIndex (0,5,8), true, (120251/200000)⟩, ⟨areaIndex (0,4,5), true, (460659/1000000)⟩, ⟨areaIndex (0,3,9), true, (621163/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 127, [43, 30, 17], ⟨areaIndex (0,1,8), true, (213883/500000)⟩⟩, ⟨.polynomial 61, [277, 31, 13], ⟨areaIndex (0,7,8), true, (458137/1000000)⟩⟩, ⟨.polynomial 62, [32, 62, 15], ⟨areaIndex (0,8,9), true, (75263/125000)⟩⟩, ⟨.polynomial 128, [73, 216, 256], ⟨areaIndex (2,3,5), true, (255351/1000000)⟩⟩, ⟨.polynomial 64, [27, 13, 248], ⟨areaIndex (2,4,9), true, (576179/1000000)⟩⟩, ⟨.polynomial 65, [52, 14, 241], ⟨areaIndex (2,5,9), true, (89329/200000)⟩⟩, ⟨.polynomial 66, [270, 116, 23], ⟨areaIndex (2,1,8), true, (380873/1000000)⟩⟩, ⟨.polynomial 67, [271, 268, 43], ⟨areaIndex (2,1,9), true, (6981/20000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (2,1,9), true, (6981/20000)⟩, ⟨areaIndex (2,1,8), true, (380873/1000000)⟩, ⟨areaIndex (2,5,9), true, (89329/200000)⟩, ⟨areaIndex (2,4,9), true, (576179/1000000)⟩, ⟨areaIndex (2,3,5), true, (255351/1000000)⟩, ⟨areaIndex (0,8,9), true, (75263/125000)⟩, ⟨areaIndex (0,7,8), true, (458137/1000000)⟩, ⟨areaIndex (0,1,8), true, (213883/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 68, [43, 19, 252], ⟨areaIndex (3,4,9), true, (517877/1000000)⟩⟩, ⟨.polynomial 129, [218, 217, 73], ⟨areaIndex (3,8,9), false, (86027/200000)⟩⟩, ⟨.polynomial 69, [91, 21, 246], ⟨areaIndex (3,5,9), true, (55431/125000)⟩⟩, ⟨.polynomial 70, [59, 257, 252], ⟨areaIndex (4,5,1), true, (297339/1000000)⟩⟩, ⟨.polynomial 130, [258, 256, 52], ⟨areaIndex (4,1,9), true, (289027/1000000)⟩⟩, ⟨.polynomial 71, [45, 257, 247], ⟨areaIndex (4,8,9), true, (213273/500000)⟩⟩, ⟨.polynomial 72, [255, 252, 53], ⟨areaIndex (5,1,6), true, (341003/1000000)⟩⟩, ⟨.polynomial 73, [34, 251, 249], ⟨areaIndex (5,8,9), true, (44947/125000)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (5,8,9), true, (44947/125000)⟩, ⟨areaIndex (5,1,6), true, (341003/1000000)⟩, ⟨areaIndex (4,8,9), true, (213273/500000)⟩, ⟨areaIndex (4,1,9), true, (289027/1000000)⟩, ⟨areaIndex (4,5,1), true, (297339/1000000)⟩, ⟨areaIndex (3,5,9), true, (55431/125000)⟩, ⟨areaIndex (3,8,9), false, (86027/200000)⟩, ⟨areaIndex (3,4,9), true, (517877/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 131, [14, 248], ⟨areaIndex (2,7,8), true, (254813/1000000)⟩⟩, ⟨.polynomial 74, [5], ⟨areaIndex (3,4,1), false, (702661/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [249, 279, 78, 62, 306, 14, 7], ⟨areaIndex (3,5,6), true, (197607/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [250, 280, 79, 63, 27, 103, 30], ⟨areaIndex (3,6,7), true, (225213/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 4,8, true⟩, [251, 281, 80, 64, 71, 30, 6], ⟨areaIndex (4,6,8), true, (65923/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,8, true⟩, [252, 282, 81, 65, 26, 50, 5], ⟨areaIndex (5,6,8), true, (45529/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 7,8, true⟩, [253, 283, 82, 66, 20, 5, 256], ⟨areaIndex (6,7,8), true, (114233/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [251, 274, 66, 84, 64, 34, 63], ⟨areaIndex (6,7,9), true, (126631/1000000)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (6,7,9), true, (126631/1000000)⟩, ⟨areaIndex (6,7,8), true, (114233/500000)⟩, ⟨areaIndex (5,6,8), true, (45529/125000)⟩, ⟨areaIndex (4,6,8), true, (65923/250000)⟩, ⟨areaIndex (3,6,7), true, (225213/1000000)⟩, ⟨areaIndex (3,5,6), true, (197607/500000)⟩, ⟨areaIndex (3,4,1), false, (702661/1000000)⟩, ⟨areaIndex (2,7,8), true, (254813/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [252, 275, 67, 85, 21, 80, 46], ⟨areaIndex (6,8,9), true, (133579/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,8, false⟩, [249, 43, 68, 310, 40, 35, 18], ⟨areaIndex (2,6,8), true, (172731/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 0,3, false⟩, [119, 53, 302, 311, 315, 34], ⟨areaIndex (0,3,6), true, (22321/125000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 0,1, true⟩, [120, 54, 303, 312, 31, 69], ⟨areaIndex (0,1,6), true, (35211/250000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 0,8, false⟩, [121, 55, 304, 313, 79, 26], ⟨areaIndex (0,6,8), true, (162883/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 0,9, true⟩, [122, 56, 305, 314, 29, 70], ⟨areaIndex (0,6,9), true, (12063/62500)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 3,5, true⟩, [123, 57, 306, 315, 259, 288, 115], ⟨areaIndex (3,5,6), false, (537251/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 3,9, true⟩, [124, 58, 307, 316, 257, 22, 42], ⟨areaIndex (3,6,9), false, (332933/1000000)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (3,6,9), false, (332933/1000000)⟩, ⟨areaIndex (3,5,6), false, (537251/1000000)⟩, ⟨areaIndex (0,6,9), true, (12063/62500)⟩, ⟨areaIndex (0,6,8), true, (162883/1000000)⟩, ⟨areaIndex (0,1,6), true, (35211/250000)⟩, ⟨areaIndex (0,3,6), true, (22321/125000)⟩, ⟨areaIndex (2,6,8), true, (172731/1000000)⟩, ⟨areaIndex (6,8,9), true, (133579/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(0,4,7), 6, 4,8, false⟩, [125, 59, 308, 317, 34, 225], ⟨areaIndex (4,6,8), false, (407737/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 4,9, true⟩, [126, 60, 309, 318, 255, 64], ⟨areaIndex (4,6,9), false, (497089/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 7,9, true⟩, [127, 61, 310, 319, 35, 278], ⟨areaIndex (6,7,9), false, (159927/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 8,9, true⟩, [128, 62, 311, 320, 252, 21, 269], ⟨areaIndex (6,8,9), false, (398743/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,4, false⟩, [258, 280, 77, 39, 52, 31], ⟨areaIndex (2,4,7), true, (63111/200000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 3,4, false⟩, [259, 281, 78, 40, 326, 28], ⟨areaIndex (3,4,7), true, (302357/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 3,9, false⟩, [260, 282, 79, 41, 45, 246], ⟨areaIndex (3,7,9), false, (22543/125000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 4,8, true⟩, [261, 283, 80, 42, 90, 25], ⟨areaIndex (4,7,8), true, (250107/1000000)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (4,7,8), true, (250107/1000000)⟩, ⟨areaIndex (3,7,9), false, (22543/125000)⟩, ⟨areaIndex (3,4,7), true, (302357/1000000)⟩, ⟨areaIndex (2,4,7), true, (63111/200000)⟩, ⟨areaIndex (6,8,9), false, (398743/1000000)⟩, ⟨areaIndex (6,7,9), false, (159927/1000000)⟩, ⟨areaIndex (4,6,9), false, (497089/1000000)⟩, ⟨areaIndex (4,6,8), false, (407737/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,5, false⟩, [261, 281, 82, 321, 46, 28], ⟨areaIndex (4,5,7), true, (14511/125000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [259, 58, 12, 13, 336, 111, 312], ⟨areaIndex (2,3,6), true, (36021/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 2,5, true⟩, [255, 27, 306, 99, 255], ⟨areaIndex (2,5,6), false, (359021/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,5, false⟩, [254, 79, 304, 307, 310, 37], ⟨areaIndex (2,5,6), true, (14097/62500)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [255, 80, 305, 308, 98, 301, 35], ⟨areaIndex (3,4,6), true, (14461/50000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [256, 81, 306, 309, 316, 97, 101], ⟨areaIndex (3,6,8), true, (60011/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 6,8, true⟩, [12, 22, 290, 73, 13, 10], ⟨areaIndex (6,7,8), false, (163869/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,4, true⟩, [248, 281, 291, 7, 98, 269], ⟨areaIndex (0,4,7), false, (437551/1000000)⟩⟩]
def state30 : List Endpoint := [⟨areaIndex (0,4,7), false, (437551/1000000)⟩, ⟨areaIndex (6,7,8), false, (163869/500000)⟩, ⟨areaIndex (3,6,8), true, (60011/500000)⟩, ⟨areaIndex (3,4,6), true, (14461/50000)⟩, ⟨areaIndex (2,5,6), true, (14097/62500)⟩, ⟨areaIndex (2,5,6), false, (359021/1000000)⟩, ⟨areaIndex (2,3,6), true, (36021/250000)⟩, ⟨areaIndex (4,5,7), true, (14511/125000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [249, 282, 292, 8, 52, 47, 325], ⟨areaIndex (0,1,7), true, (56039/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,9, true⟩, [250, 283, 293, 9, 49, 46], ⟨areaIndex (0,7,9), true, (12099/50000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,9, true⟩, [251, 284, 294, 10, 45, 74], ⟨areaIndex (2,7,9), true, (175403/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [252, 285, 295, 11, 69, 68, 87], ⟨areaIndex (1,6,7), true, (168573/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,9, true⟩, [253, 286, 296, 12, 39, 74], ⟨areaIndex (1,7,9), true, (54397/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,5, false⟩, [149, 1, 291, 294, 320, 9], ⟨areaIndex (2,5,7), true, (185503/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 5,8, true⟩, [150, 2, 292, 295, 75, 32], ⟨areaIndex (5,7,8), true, (178409/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [255, 289, 291, 0, 40, 72, 91], ⟨areaIndex (1,6,7), true, (88439/500000)⟩⟩]
def state31 : List Endpoint := [⟨areaIndex (1,6,7), true, (88439/500000)⟩, ⟨areaIndex (5,7,8), true, (178409/1000000)⟩, ⟨areaIndex (2,5,7), true, (185503/1000000)⟩, ⟨areaIndex (1,7,9), true, (54397/500000)⟩, ⟨areaIndex (1,6,7), true, (168573/1000000)⟩, ⟨areaIndex (2,7,9), true, (175403/1000000)⟩, ⟨areaIndex (0,7,9), true, (12099/50000)⟩, ⟨areaIndex (0,1,7), true, (56039/250000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 132, [287, 26, 317], ⟨areaIndex (0,2,6), false, (47547/250000)⟩⟩, ⟨.polynomial 76, [30, 29, 308], ⟨areaIndex (0,3,1), true, (103103/250000)⟩⟩, ⟨.polynomial 77, [31, 334, 38], ⟨areaIndex (0,3,7), true, (496781/1000000)⟩⟩, ⟨.polynomial 78, [32, 29, 73], ⟨areaIndex (0,3,9), true, (629503/1000000)⟩⟩, ⟨.polynomial 133, [345, 32, 78], ⟨areaIndex (0,4,1), true, (59353/125000)⟩⟩, ⟨.polynomial 79, [13, 346, 337], ⟨areaIndex (4,6,7), false, (251551/1000000)⟩⟩, ⟨.polynomial 134, [65, 12, 306], ⟨areaIndex (0,4,9), true, (363201/500000)⟩⟩, ⟨.polynomial 135, [344, 14, 304], ⟨areaIndex (0,5,1), true, (102539/250000)⟩⟩]
def state32 : List Endpoint := [⟨areaIndex (0,5,1), true, (102539/250000)⟩, ⟨areaIndex (0,4,9), true, (363201/500000)⟩, ⟨areaIndex (4,6,7), false, (251551/1000000)⟩, ⟨areaIndex (0,4,1), true, (59353/125000)⟩, ⟨areaIndex (0,3,9), true, (629503/1000000)⟩, ⟨areaIndex (0,3,7), true, (496781/1000000)⟩, ⟨areaIndex (0,3,1), true, (103103/250000)⟩, ⟨areaIndex (0,2,6), false, (47547/250000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 80, [345, 14, 300], ⟨areaIndex (0,5,9), true, (21399/50000)⟩⟩, ⟨.polynomial 81, [341, 36, 42], ⟨areaIndex (0,7,8), true, (484349/1000000)⟩⟩, ⟨.polynomial 136, [37, 36, 41], ⟨areaIndex (0,8,9), true, (623049/1000000)⟩⟩, ⟨.polynomial 82, [25, 331, 318], ⟨areaIndex (2,3,1), true, (82521/250000)⟩⟩, ⟨.polynomial 83, [31, 17, 312], ⟨areaIndex (2,4,9), true, (291979/500000)⟩⟩, ⟨.polynomial 84, [15, 18, 305], ⟨areaIndex (2,5,9), true, (226953/500000)⟩⟩, ⟨.polynomial 85, [334, 44, 87], ⟨areaIndex (2,1,8), true, (200499/500000)⟩⟩, ⟨.polynomial 2, [33, 82, 315], ⟨areaIndex (3,4,9), true, (65129/125000)⟩⟩]
def state33 : List Endpoint := [⟨areaIndex (3,4,9), true, (65129/125000)⟩, ⟨areaIndex (2,1,8), true, (200499/500000)⟩, ⟨areaIndex (2,5,9), true, (226953/500000)⟩, ⟨areaIndex (2,4,9), true, (291979/500000)⟩, ⟨areaIndex (2,3,1), true, (82521/250000)⟩, ⟨areaIndex (0,8,9), true, (623049/1000000)⟩, ⟨areaIndex (0,7,8), true, (484349/1000000)⟩, ⟨areaIndex (0,5,9), true, (21399/50000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 87, [31, 318, 313], ⟨areaIndex (4,5,1), true, (37761/125000)⟩⟩, ⟨.polynomial 137, [319, 317, 20], ⟨areaIndex (4,1,9), true, (147397/500000)⟩⟩, ⟨.polynomial 138, [101, 318, 50], ⟨areaIndex (4,6,9), true, (425053/1000000)⟩⟩, ⟨.polynomial 4, [35, 319, 309], ⟨areaIndex (4,8,9), true, (436107/1000000)⟩⟩, ⟨.polynomial 88, [317, 314, 20], ⟨areaIndex (5,1,6), true, (181439/500000)⟩⟩, ⟨.polynomial 89, [315, 313, 53], ⟨areaIndex (5,6,9), true, (312631/1000000)⟩⟩, ⟨.polynomial 90, [367, 354, 19, 363, 30], ⟨areaIndex (0,3,6), true, (188219/1000000)⟩⟩, ⟨.polynomial 139, [18, 355, 364, 30, 31], ⟨areaIndex (0,1,6), true, (29713/200000)⟩⟩]
def state34 : List Endpoint := [⟨areaIndex (0,1,6), true, (29713/200000)⟩, ⟨areaIndex (0,3,6), true, (188219/1000000)⟩, ⟨areaIndex (5,6,9), true, (312631/1000000)⟩, ⟨areaIndex (5,1,6), true, (181439/500000)⟩, ⟨areaIndex (4,8,9), true, (436107/1000000)⟩, ⟨areaIndex (4,6,9), true, (425053/1000000)⟩, ⟨areaIndex (4,1,9), true, (147397/500000)⟩, ⟨areaIndex (4,5,1), true, (37761/125000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 91, [365, 30, 17, 356, 32], ⟨areaIndex (0,6,9), true, (102913/500000)⟩⟩, ⟨.polynomial 94, [23, 134, 367, 334, 310], ⟨areaIndex (3,1,8), true, (169493/1000000)⟩⟩, ⟨.polynomial 140, [14, 336, 353, 339, 107], ⟨areaIndex (2,3,4), true, (76109/500000)⟩⟩, ⟨.polynomial 141, [0, 129, 15, 11, 65], ⟨areaIndex (2,3,9), true, (7939/25000)⟩⟩, ⟨.polynomial 95, [355, 12, 0, 338, 74], ⟨areaIndex (2,3,4), true, (2833/15625)⟩⟩, ⟨.polynomial 96, [343, 3, 339, 338, 67], ⟨areaIndex (3,5,8), true, (2087/15625)⟩⟩, ⟨.polynomial 97, [339, 40, 0, 337, 55], ⟨areaIndex (3,1,8), true, (23291/125000)⟩⟩, ⟨.polynomial 16, [376, 11, 24, 341, 295], ⟨areaIndex (0,4,8), true, (361831/1000000)⟩⟩]
def state35 : List Endpoint := [⟨areaIndex (0,4,8), true, (361831/1000000)⟩, ⟨areaIndex (3,1,8), true, (23291/125000)⟩, ⟨areaIndex (3,5,8), true, (2087/15625)⟩, ⟨areaIndex (2,3,4), true, (2833/15625)⟩, ⟨areaIndex (2,3,9), true, (7939/25000)⟩, ⟨areaIndex (2,3,4), true, (76109/500000)⟩, ⟨areaIndex (3,1,8), true, (169493/1000000)⟩, ⟨areaIndex (0,6,9), true, (102913/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 142, [27, 12, 0, 14, 310], ⟨areaIndex (4,1,8), true, (24821/62500)⟩⟩, ⟨.polynomial 98, [4, 13, 20, 343, 297], ⟨areaIndex (2,4,8), true, (203547/1000000)⟩⟩, ⟨.polynomial 20, [96, 331, 371, 17, 311], ⟨areaIndex (4,5,7), true, (7301/62500)⟩⟩, ⟨.polynomial 22, [23, 330, 83, 344, 304], ⟨areaIndex (3,1,9), true, (360267/1000000)⟩⟩, ⟨.polynomial 143, [21, 18, 84, 3, 307], ⟨areaIndex (1,8,9), true, (76861/250000)⟩⟩, ⟨.polynomial 144, [14, 354, 12, 51, 61], ⟨areaIndex (0,2,6), true, (141651/1000000)⟩⟩, ⟨.polynomial 145, [14, 355, 13, 358, 37], ⟨areaIndex (1,6,9), true, (173293/1000000)⟩⟩, ⟨.polynomial 146, [380, 75, 371, 50, 33], ⟨areaIndex (0,3,6), true, (190189/1000000)⟩⟩]
def state36 : List Endpoint := [⟨areaIndex (0,3,6), true, (190189/1000000)⟩, ⟨areaIndex (1,6,9), true, (173293/1000000)⟩, ⟨areaIndex (0,2,6), true, (141651/1000000)⟩, ⟨areaIndex (1,8,9), true, (76861/250000)⟩, ⟨areaIndex (3,1,9), true, (360267/1000000)⟩, ⟨areaIndex (4,5,7), true, (7301/62500)⟩, ⟨areaIndex (2,4,8), true, (203547/1000000)⟩, ⟨areaIndex (4,1,8), true, (24821/62500)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 147, [0, 1, 15, 347, 64], ⟨areaIndex (0,1,6), true, (19561/125000)⟩⟩, ⟨.polynomial 148, [55, 19, 358, 78, 65], ⟨areaIndex (2,5,6), true, (49139/200000)⟩⟩, ⟨.polynomial 149, [362, 20, 359, 21, 55], ⟨areaIndex (1,6,9), true, (87491/500000)⟩⟩, ⟨.polynomial 103, [102, 333, 33, 343, 292], ⟨areaIndex (0,7,9), true, (256281/1000000)⟩⟩, ⟨.polynomial 103, [103, 334, 34, 344, 101], ⟨areaIndex (4,7,8), true, (8329/31250)⟩⟩, ⟨.polynomial 150, [10, 78, 0, 339, 39], ⟨areaIndex (5,7,8), true, (25579/125000)⟩⟩, ⟨.polynomial 151, [11, 336, 346, 0, 295], ⟨areaIndex (5,7,9), true, (47033/500000)⟩⟩, ⟨.polynomial 152, [389, 27, 36, 357, 105], ⟨areaIndex (3,8,9), true, (191531/1000000)⟩⟩]
def state37 : List Endpoint := [⟨areaIndex (3,8,9), true, (191531/1000000)⟩, ⟨areaIndex (5,7,9), true, (47033/500000)⟩, ⟨areaIndex (5,7,8), true, (25579/125000)⟩, ⟨areaIndex (4,7,8), true, (8329/31250)⟩, ⟨areaIndex (0,7,9), true, (256281/1000000)⟩, ⟨areaIndex (1,6,9), true, (87491/500000)⟩, ⟨areaIndex (2,5,6), true, (49139/200000)⟩, ⟨areaIndex (0,1,6), true, (19561/125000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 153, [14, 11, 33, 28, 306], ⟨areaIndex (2,8,9), true, (383677/1000000)⟩⟩, ⟨.polynomial 154, [45, 366, 24, 21, 336], ⟨areaIndex (3,6,9), true, (260199/1000000)⟩⟩, ⟨.polynomial 27, [37, 340, 1, 350, 307], ⟨areaIndex (2,7,9), true, (89311/500000)⟩⟩, ⟨.polynomial 155, [1, 31, 3, 32, 315], ⟨areaIndex (6,8,9), true, (29741/100000)⟩⟩, ⟨.polynomial 28, [36, 342, 4, 352, 309], ⟨areaIndex (3,7,9), true, (8221/62500)⟩⟩, ⟨.polynomial 156, [35, 1, 33, 10, 75], ⟨areaIndex (1,8,9), true, (329891/1000000)⟩⟩, ⟨.polynomial 157, [36, 344, 354, 0, 311], ⟨areaIndex (1,7,9), true, (57657/500000)⟩⟩, ⟨.polynomial 158, [75, 335, 1, 396, 12, 23, 48], ⟨areaIndex (1,6,8), false, (264089/1000000)⟩⟩]
def state38 : List Endpoint := [⟨areaIndex (1,6,8), false, (264089/1000000)⟩, ⟨areaIndex (1,7,9), true, (57657/500000)⟩, ⟨areaIndex (1,8,9), true, (329891/1000000)⟩, ⟨areaIndex (3,7,9), true, (8221/62500)⟩, ⟨areaIndex (6,8,9), true, (29741/100000)⟩, ⟨areaIndex (2,7,9), true, (89311/500000)⟩, ⟨areaIndex (3,6,9), true, (260199/1000000)⟩, ⟨areaIndex (2,8,9), true, (383677/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 106, [70, 47, 373, 400, 28, 394, 80], ⟨areaIndex (0,2,5), true, (95599/200000)⟩⟩, ⟨.polynomial 31, [357, 401, 4, 119, 41, 394, 199], ⟨areaIndex (0,5,9), true, (22337/50000)⟩⟩, ⟨.polynomial 108, [368, 0, 38, 402, 10, 120, 322], ⟨areaIndex (0,5,8), true, (85533/125000)⟩⟩, ⟨.polynomial 159, [366, 0, 69, 51, 28, 397, 344], ⟨areaIndex (1,6,8), true, (153687/1000000)⟩⟩, ⟨.polynomial 32, [350, 122, 40, 397, 360, 1, 335], ⟨areaIndex (4,7,8), true, (671/2500)⟩⟩, ⟨.polynomial 160, [371, 36, 41, 21, 13, 402, 325], ⟨areaIndex (0,6,8), true, (45743/250000)⟩⟩, ⟨.polynomial 161, [352, 403, 42, 394, 362, 0, 311], ⟨areaIndex (0,6,9), true, (208379/1000000)⟩⟩, ⟨.polynomial 162, [33, 25, 4, 77, 405, 21, 348], ⟨areaIndex (2,6,8), true, (43621/250000)⟩⟩]
def state39 : List Endpoint := [⟨areaIndex (2,6,8), true, (43621/250000)⟩, ⟨areaIndex (0,6,9), true, (208379/1000000)⟩, ⟨areaIndex (0,6,8), true, (45743/250000)⟩, ⟨areaIndex (4,7,8), true, (671/2500)⟩, ⟨areaIndex (1,6,8), true, (153687/1000000)⟩, ⟨areaIndex (0,5,8), true, (85533/125000)⟩, ⟨areaIndex (0,5,9), true, (22337/50000)⟩, ⟨areaIndex (0,2,5), true, (95599/200000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 110, [378, 49, 47, 391, 373, 30, 102], ⟨areaIndex (2,5,8), true, (338853/1000000)⟩⟩, ⟨.polynomial 111, [127, 382, 403, 52, 406, 51, 352], ⟨areaIndex (4,5,6), true, (146329/500000)⟩⟩, ⟨.polynomial 40, [407, 15, 398, 53, 125, 383, 353], ⟨areaIndex (4,6,7), true, (112687/500000)⟩⟩, ⟨.polynomial 40, [61, 354, 408, 16, 126, 384, 399], ⟨areaIndex (2,4,9), false, (717993/1000000)⟩⟩, ⟨.polynomial 114, [34, 32, 48, 56, 55, 37, 106], ⟨areaIndex (2,8,9), true, (5801/12500)⟩⟩, ⟨.polynomial 163, [104, 33, 49, 376, 50, 38, 107], ⟨areaIndex (6,8,9), true, (305633/1000000)⟩⟩, ⟨.polynomial 164, [32, 22, 387, 412, 7, 397, 357], ⟨areaIndex (3,6,8), true, (121753/1000000)⟩⟩, ⟨.polynomial 165, [361, 5, 1, 36, 92, 330, 80], ⟨areaIndex (4,5,9), true, (99893/1000000)⟩⟩]
def state40 : List Endpoint := [⟨areaIndex (4,5,9), true, (99893/1000000)⟩, ⟨areaIndex (3,6,8), true, (121753/1000000)⟩, ⟨areaIndex (6,8,9), true, (305633/1000000)⟩, ⟨areaIndex (2,8,9), true, (5801/12500)⟩, ⟨areaIndex (2,4,9), false, (717993/1000000)⟩, ⟨areaIndex (4,6,7), true, (112687/500000)⟩, ⟨areaIndex (4,5,6), true, (146329/500000)⟩, ⟨areaIndex (2,5,8), true, (338853/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 166, [8, 372, 3, 5, 389, 11, 92], ⟨areaIndex (2,4,7), true, (182799/500000)⟩⟩, ⟨.polynomial 167, [35, 53, 390, 41, 10, 39, 360], ⟨areaIndex (4,6,8), true, (289461/1000000)⟩⟩, ⟨.polynomial 168, [359, 6, 425, 2, 17, 58, 67], ⟨areaIndex (2,3,5), false, (481677/1000000)⟩⟩, ⟨.polynomial 169, [43, 32, 55, 34, 68, 15, 348], ⟨areaIndex (4,1,6), true, (70419/250000)⟩⟩, ⟨.polynomial 170, [386, 396, 42, 383, 403, 0, 20], ⟨areaIndex (2,3,4), true, (203623/1000000)⟩⟩, ⟨.polynomial 171, [47, 397, 12, 384, 404, 56, 2], ⟨areaIndex (1,6,8), true, (6451/40000)⟩⟩, ⟨.polynomial 172, [60, 7, 42, 4, 62, 0, 98], ⟨areaIndex (3,4,1), true, (281139/500000)⟩⟩, ⟨.polynomial 172, [61, 8, 43, 5, 63, 1, 117], ⟨areaIndex (6,8,9), true, (319079/1000000)⟩⟩]
def state41 : List Endpoint := [⟨areaIndex (6,8,9), true, (319079/1000000)⟩, ⟨areaIndex (3,4,1), true, (281139/500000)⟩, ⟨areaIndex (1,6,8), true, (6451/40000)⟩, ⟨areaIndex (2,3,4), true, (203623/1000000)⟩, ⟨areaIndex (4,1,6), true, (70419/250000)⟩, ⟨areaIndex (2,3,5), false, (481677/1000000)⟩, ⟨areaIndex (4,6,8), true, (289461/1000000)⟩, ⟨areaIndex (2,4,7), true, (182799/500000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 173, [3, 37, 1, 397, 68, 61, 104], ⟨areaIndex (2,4,1), true, (685499/1000000)⟩⟩, ⟨.polynomial 174, [69, 1, 50, 398, 408, 38, 105], ⟨areaIndex (2,1,8), true, (16691/40000)⟩⟩, ⟨.polynomial 50, [426, 372, 52, 38, 424, 35, 358], ⟨areaIndex (3,7,9), true, (131773/1000000)⟩⟩, ⟨.polynomial 175, [6, 28, 2, 0, 71, 383, 121], ⟨areaIndex (2,7,9), true, (205659/1000000)⟩⟩, ⟨.polynomial 123, [7, 374, 394, 0, 411, 384, 101], ⟨areaIndex (2,4,8), true, (259017/1000000)⟩⟩, ⟨.polynomial 176, [4, 375, 3, 385, 0, 30, 343], ⟨areaIndex (2,7,9), true, (21397/100000)⟩⟩, ⟨.polynomial 64, [13, 0, 386], ⟨areaIndex (2,4,9), true, (84071/125000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 2,9, true⟩, [95, 20, 419, 428, 374, 0, 1], ⟨areaIndex (2,6,9), false, (42669/500000)⟩⟩]
def state42 : List Endpoint := [⟨areaIndex (2,6,9), false, (42669/500000)⟩, ⟨areaIndex (2,4,9), true, (84071/125000)⟩, ⟨areaIndex (2,7,9), true, (21397/100000)⟩, ⟨areaIndex (2,4,8), true, (259017/1000000)⟩, ⟨areaIndex (2,7,9), true, (205659/1000000)⟩, ⟨areaIndex (3,7,9), true, (131773/1000000)⟩, ⟨areaIndex (2,1,8), true, (16691/40000)⟩, ⟨areaIndex (2,4,1), true, (685499/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 5)
    (hbox : BoundsRmppmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : False := by
  have hs := signs_hold p hc hbox hEHQ hACP hAEP hBHP hBPS hCQS hEQS hQRS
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
  have hstate7 := replayWithCorners_sound hs hx hr hstate6 checked7
  have hstate8 := replayWithCorners_sound hs hx hr hstate7 checked8
  have hstate9 := replayWithCorners_sound hs hx hr hstate8 checked9
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
  have hstate11 := replayWithCorners_sound hs hx hr hstate10 checked11
  have hstate12 := replayWithCorners_sound hs hx hr hstate11 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  exact false_of_endpoints (index := areaIndex (2,6,9))
    (l := 405) (u := 0) (low := (93/1000)) (high := (42669/500000))
    hstate42 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 5)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : False := by
  have hbox := BoundsRmppmm.bounds_hold p hc hEHQ hACP hAEP hBHP hBPS
  exact Stage0.excluded p hc hbox hEHQ hACP hAEP hBHP hBPS hCQS hEQS hQRS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_FS.Rmppmmpmm
