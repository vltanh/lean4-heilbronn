module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABFS
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABFSBoundsRmppmm

/-! The scalar contradiction of the AB/FS route Rmppmmpp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_FS.Rmppmmpp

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

def facts : List SFact := [Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (7,8,9) false, Bracket.fact (6,8,0) false, Bracket.fact (6,8,1) true, Bracket.fact (6,8,9) true, Bracket.fact (1,7,8) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (2,4,6) true, Bracket.fact (0,7,8) false, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,7,9) true, Bracket.fact (4,7,9) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 5)
    (hbox : BoundsRmppmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,7,9) true :: Bracket.fact (4,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) true hEQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩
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
  have hf19 : SFact.Holds W (Bracket.fact (7,8,9) false) := by
    have hout : ¬ InTriangle (W 9) (W 7) (W 8) (W 4) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        ((hQ 6)) (p.vertex_edge_nonneg 6 3) (p.vertex_edge_nonneg 6 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 8 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,9)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (4,7,9)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (7,8,9) false
    exact h
  let tb20 := (Bracket.fact (7,8,9) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (0,5,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 5) (V 0) (V 1) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 5) (j := 0) (k := 1) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.1
      rw [← sarea_cycle (V 5) (V 0) (V 1)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 0 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,7)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (2,5,7)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (0,5,7) true
    change 0 < sarea (W 0) (W 5) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb21 := (Bracket.fact (0,5,7) true) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  have hf21 : SFact.Holds W (Bracket.fact (0,5,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 0) (V 5) (V 6) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 6 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 5 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hfar hnear
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 0 5 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,9,6)) (sg := true) ht21 (by decide)) (Bracket.read_sound (b := (9,0,6)) (sg := true) ht21 (by decide))
    apply Bracket.fact_intro (0,5,6) false
    exact h
  let tb22 := (Bracket.fact (0,5,6) false) :: tb21
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    List.forall_mem_cons.mpr ⟨hf21,ht21⟩
  exact ht22

def seeds : List Endpoint := [⟨areaIndex (1,7,9), false, (23902267847/100000000000)⟩, ⟨areaIndex (4,5,9), false, (179964669011/500000000000)⟩, ⟨areaIndex (4,5,1), false, (62857608517/125000000000)⟩, ⟨areaIndex (3,7,9), false, (10431455591/31250000000)⟩, ⟨areaIndex (3,5,9), false, (317249/500000)⟩, ⟨areaIndex (3,5,1), false, (847127/1000000)⟩, ⟨areaIndex (3,4,5), false, (269439/1000000)⟩, ⟨areaIndex (2,1,7), false, (1259456439/2500000000)⟩, ⟨areaIndex (2,5,9), false, (317249/500000)⟩, ⟨areaIndex (2,5,1), false, (198255756053/250000000000)⟩, ⟨areaIndex (0,1,8), false, (89603/125000)⟩, ⟨areaIndex (0,5,1), false, (75905120581/125000000000)⟩, ⟨areaIndex (0,4,1), false, (89603/125000)⟩, ⟨areaIndex (0,4,5), false, (611234834679/1000000000000)⟩, ⟨areaIndex (0,3,9), false, (198724900623/250000000000)⟩, ⟨areaIndex (0,3,7), false, (170628237097/250000000000)⟩, ⟨areaIndex (0,3,1), false, (75905120581/125000000000)⟩, ⟨areaIndex (0,3,5), false, (847127/1000000)⟩, ⟨areaIndex (0,3,4), false, (87161386317/125000000000)⟩, ⟨areaIndex (0,2,9), false, (59524387551/125000000000)⟩, ⟨areaIndex (0,2,5), false, (19934336773/31250000000)⟩, ⟨areaIndex (1,7,9), true, (93/1000)⟩, ⟨areaIndex (5,7,9), true, (93/1000)⟩, ⟨areaIndex (5,6,9), true, (279/1000)⟩, ⟨areaIndex (5,6,7), true, (93/1000)⟩, ⟨areaIndex (5,1,9), true, (93/1000)⟩, ⟨areaIndex (5,1,7), true, (93/1000)⟩, ⟨areaIndex (5,1,6), true, (279/1000)⟩, ⟨areaIndex (4,7,9), true, (93/1000)⟩, ⟨areaIndex (4,5,9), true, (279/1000)⟩, ⟨areaIndex (4,5,8), true, (93/1000)⟩, ⟨areaIndex (4,5,1), true, (279/1000)⟩, ⟨areaIndex (3,1,6), true, (93/1000)⟩, ⟨areaIndex (3,5,6), true, (349281/1000000)⟩, ⟨areaIndex (3,5,1), true, (730561/1000000)⟩, ⟨areaIndex (3,4,8), true, (93/1000)⟩, ⟨areaIndex (3,4,7), true, (108966004297/500000000000)⟩, ⟨areaIndex (3,4,6), true, (61047729639/250000000000)⟩, ⟨areaIndex (3,4,1), true, (62142391483/125000000000)⟩, ⟨areaIndex (3,4,5), true, (152873/1000000)⟩, ⟨areaIndex (2,6,9), true, (93/1000)⟩, ⟨areaIndex (2,1,9), true, (279/1000)⟩, ⟨areaIndex (2,1,6), true, (93/1000)⟩, ⟨areaIndex (2,5,1), true, (347/500)⟩, ⟨areaIndex (2,4,9), true, (211065419731/500000000000)⟩, ⟨areaIndex (2,4,1), true, (33391356071/62500000000)⟩, ⟨areaIndex (2,4,5), true, (30877326649/125000000000)⟩, ⟨areaIndex (2,3,8), true, (93/1000)⟩, ⟨areaIndex (2,3,1), true, (279/1000)⟩, ⟨areaIndex (2,3,5), true, (252563/1000000)⟩, ⟨areaIndex (0,6,7), true, (93/1000)⟩, ⟨areaIndex (0,5,9), true, (279/1000)⟩, ⟨areaIndex (0,5,8), true, (536083099313/1000000000000)⟩, ⟨areaIndex (0,5,7), true, (93/1000)⟩, ⟨areaIndex (0,5,6), true, (93/1000)⟩, ⟨areaIndex (0,4,7), true, (279/1000)⟩, ⟨areaIndex (0,4,6), true, (93/1000)⟩, ⟨areaIndex (0,3,8), true, (1541473687/12500000000)⟩, ⟨areaIndex (0,3,5), true, (730561/1000000)⟩, ⟨areaIndex (0,3,4), true, (388765165321/1000000000000)⟩, ⟨areaIndex (0,2,7), true, (279/1000)⟩, ⟨areaIndex (0,2,6), true, (93/1000)⟩, ⟨areaIndex (0,2,3), true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRmppmm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,7,9) true (23902267847/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 1 7 9 true
              [(1,[8, 13]), (-1,[5, 8]), (-1,[9, 12]), (1,[5, 12])] ((23902267847/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,9) true (179964669011/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 4 5 9 true
              [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), (1,[]), (1,[3, 12])] ((179964669011/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (62857608517/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((62857608517/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,7,9) true (10431455591/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 3 7 9 true
              [(1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), (1,[2, 9])] ((10431455591/31250000000))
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
    cap_seed hs (3,5,1) true (847127/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((847127/1000000))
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
    cap_seed hs (2,1,7) false (1259456439/2500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 2 1 7 false
              [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5])] ((1259456439/2500000000))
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
    cap_seed hs (0,1,8) false (89603/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((89603/125000))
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
    cap_seed hs (0,2,5) true (19934336773/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((19934336773/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,6) true (349281/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 3 5 6 false
              [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-349281/1000000))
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
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,3,5) true (252563/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 2 3 5 false
              [(-1,[2]), (1,[1])] ((-252563/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,8) true (1541473687/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 0 3 8 false
              [(-1,[2, 11]), (1,[0, 2]), (-1,[0, 10])] ((-1541473687/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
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
    cost_seed p.domain hs (0,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,4,5) 6
def clause : Clause := [(rel.index facts true).getD []]
end C0

namespace C1
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C1

namespace C2
def rel : Relation := Relation.fan (4,5,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,2,3,4,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,2,3,5,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,3,4,5,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨5,0,2,1,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,0,3,4,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,0,4,1,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,0,4,7,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,2,4,1,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨5,3,4,6,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨5,3,4,7,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨5,4,1,6,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨1,2,4,5,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨1,3,4,5,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨6,0,4,5,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨7,3,4,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C21

namespace C22
def rel : Relation := Relation.six 0 3 2 5 6 9
def clause : Clause := [(rel.index facts true).getD []]
end C22

namespace C23
def rel : Relation := Relation.six 0 4 2 3 1 6
def clause : Clause := [(rel.index facts false).getD []]
end C23

namespace C24
def rel : Relation := Relation.six 0 5 2 1 6 9
def clause : Clause := [(rel.index facts true).getD []]
end C24

namespace C25
def rel : Relation := Relation.six 0 6 3 4 5 8
def clause : Clause := [(rel.index facts false).getD []]
end C25

namespace C26
def rel : Relation := Relation.six 0 6 4 1 7 9
def clause : Clause := [(rel.index facts false).getD []]
end C26

namespace C27
def rel : Relation := Relation.six 2 1 3 5 7 9
def clause : Clause := [(rel.index facts true).getD []]
end C27

namespace C28
def rel : Relation := Relation.six 2 1 4 5 7 9
def clause : Clause := [(rel.index facts true).getD []]
end C28

namespace C29
def rel : Relation := Relation.six 2 6 3 5 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C29

namespace C30
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [(rel.index facts false).getD []]
end C30

namespace C31
def rel : Relation := Relation.six 3 1 0 4 5 9
def clause : Clause := [(rel.index facts true).getD []]
end C31

namespace C32
def rel : Relation := Relation.six 3 1 4 5 6 9
def clause : Clause := [(rel.index facts true).getD []]
end C32

namespace C33
def rel : Relation := Relation.six 3 1 4 5 7 9
def clause : Clause := [(rel.index facts true).getD []]
end C33

namespace C34
def rel : Relation := Relation.six 4 9 0 5 1 7
def clause : Clause := [(rel.index facts true).getD []]
end C34

namespace C35
def rel : Relation := Relation.six 4 9 5 1 6 7
def clause : Clause := [(rel.index facts true).getD []]
end C35

namespace C36
def rel : Relation := Relation.six 5 7 3 4 1 6
def clause : Clause := [(rel.index facts false).getD []]
end C36

namespace C37
def rel : Relation := Relation.six 1 6 0 3 5 8
def clause : Clause := [(rel.index facts true).getD []]
end C37

namespace C38
def rel : Relation := Relation.six 7 9 2 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C38

namespace C39
def rel : Relation := Relation.six 7 9 3 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C39

namespace C40
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C40

namespace C41
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C41

namespace C42
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C42

namespace C43
def rel : Relation := Relation.affine (2,1,6,9)
def clause : Clause := [(rel.index facts true).getD []]
end C43

namespace C44
def rel : Relation := Relation.affine (2,1,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C44

namespace C45
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C45

namespace C46
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C46

namespace C47
def rel : Relation := Relation.affine (4,5,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C47

namespace C48
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C48

namespace C49
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C49

namespace C50
def terms : SignedPoly := [((249/1000),[]), (-1,[(9,1,0)])]
def clause : Clause := [(terms.index facts).getD []]
end C50

namespace C51
def terms : SignedPoly := [((249/1000),[]), (-1,[(1,0,2)])]
def clause : Clause := [(terms.index facts).getD []]
end C51

namespace C52
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [(rel.index facts false).getD []]
end C52

namespace C53
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨2,1,6,7,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨3,5,1,7,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨1,0,2,5,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨1,2,3,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨1,2,3,6,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C58

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs C0.rel true (by decide) (by decide +kernel),
    equation_clause hs C1.rel true (by decide) (by decide +kernel),
    equation_clause hs C2.rel true (by decide) (by decide +kernel),
    equation_clause hs C3.rel false (by decide) (by decide +kernel),
    equation_clause hs C4.rel false (by decide) (by decide +kernel),
    equation_clause hs C5.rel true (by decide) (by decide +kernel),
    equation_clause hs C6.rel true (by decide) (by decide +kernel),
    equation_clause hs C7.rel false (by decide) (by decide +kernel),
    equation_clause hs C8.rel true (by decide) (by decide +kernel),
    equation_clause hs C9.rel false (by decide) (by decide +kernel),
    equation_clause hs C10.rel false (by decide) (by decide +kernel),
    equation_clause hs C11.rel true (by decide) (by decide +kernel),
    equation_clause hs C12.rel true (by decide) (by decide +kernel),
    equation_clause hs C13.rel true (by decide) (by decide +kernel),
    equation_clause hs C14.rel true (by decide) (by decide +kernel),
    equation_clause hs C15.rel true (by decide) (by decide +kernel),
    equation_clause hs C16.rel false (by decide) (by decide +kernel),
    equation_clause hs C17.rel true (by decide) (by decide +kernel),
    equation_clause hs C18.rel true (by decide) (by decide +kernel),
    equation_clause hs C19.rel false (by decide) (by decide +kernel),
    equation_clause hs C20.rel false (by decide) (by decide +kernel),
    equation_clause hs C21.rel true (by decide) (by decide +kernel),
    equation_clause hs C22.rel true (by decide) (by decide +kernel),
    equation_clause hs C23.rel false (by decide) (by decide +kernel),
    equation_clause hs C24.rel true (by decide) (by decide +kernel),
    equation_clause hs C25.rel false (by decide) (by decide +kernel),
    equation_clause hs C26.rel false (by decide) (by decide +kernel),
    equation_clause hs C27.rel true (by decide) (by decide +kernel),
    equation_clause hs C28.rel true (by decide) (by decide +kernel),
    equation_clause hs C29.rel true (by decide) (by decide +kernel),
    equation_clause hs C30.rel false (by decide) (by decide +kernel),
    equation_clause hs C31.rel true (by decide) (by decide +kernel),
    equation_clause hs C32.rel true (by decide) (by decide +kernel),
    equation_clause hs C33.rel true (by decide) (by decide +kernel),
    equation_clause hs C34.rel true (by decide) (by decide +kernel),
    equation_clause hs C35.rel true (by decide) (by decide +kernel),
    equation_clause hs C36.rel false (by decide) (by decide +kernel),
    equation_clause hs C37.rel true (by decide) (by decide +kernel),
    equation_clause hs C38.rel false (by decide) (by decide +kernel),
    equation_clause hs C39.rel false (by decide) (by decide +kernel),
    equation_clause hs C40.rel true (by decide) (by decide +kernel),
    equation_clause hs C41.rel true (by decide) (by decide +kernel),
    equation_clause hs C42.rel false (by decide) (by decide +kernel),
    equation_clause hs C43.rel true (by decide) (by decide +kernel),
    equation_clause hs C44.rel false (by decide) (by decide +kernel),
    equation_clause hs C45.rel true (by decide) (by decide +kernel),
    equation_clause hs C46.rel false (by decide) (by decide +kernel),
    equation_clause hs C47.rel false (by decide) (by decide +kernel),
    equation_clause hs C48.rel true (by decide) (by decide +kernel),
    signed_clause hs C49.terms (by simpa [C49.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C50.terms (by
      have hO := p.occupied_ear 4 1 (by decide) (triangleTests_sound (a := 4) (b := 5) (c := 9) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 4) (j := 6) (by decide) hO
      change sarea (W 9) (W 1) (W 0) < 249/1000 at hcap
      norm_num [C50.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C51.terms (by
      have hO := p.occupied_ear 4 1 (by decide) (triangleTests_sound (a := 4) (b := 5) (c := 9) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 4) (j := 7) (by decide) hO
      change sarea (W 1) (W 0) (W 2) < 249/1000 at hcap
      norm_num [C51.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    equation_clause hs C52.rel false (by decide) (by decide +kernel),
    equation_clause hs C53.rel true (by decide) (by decide +kernel),
    equation_clause hs C54.rel true (by decide) (by decide +kernel),
    equation_clause hs C55.rel false (by decide) (by decide +kernel),
    equation_clause hs C56.rel true (by decide) (by decide +kernel),
    equation_clause hs C57.rel false (by decide) (by decide +kernel),
    equation_clause hs C58.rel true (by decide) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [13, 56, 54], ⟨areaIndex (4,5,6), false, (85047/200000)⟩⟩, ⟨.polynomial 1, [10, 43, 28], ⟨areaIndex (2,5,6), false, (13157/31250)⟩⟩, ⟨.polynomial 2, [3, 30, 24], ⟨areaIndex (4,5,7), false, (17393/100000)⟩⟩, ⟨.polynomial 3, [65, 58, 63, 62, 18], ⟨areaIndex (0,2,4), true, (196937/1000000)⟩⟩, ⟨.polynomial 4, [66, 57, 64, 62, 19], ⟨areaIndex (0,2,5), true, (311313/1000000)⟩⟩, ⟨.polynomial 5, [64, 59, 63, 61, 18], ⟨areaIndex (0,3,6), true, (85153/500000)⟩⟩, ⟨.polynomial 6, [64, 41, 63, 45, 24], ⟨areaIndex (3,5,8), true, (124473/1000000)⟩⟩, ⟨.polynomial 7, [2, 33, 60, 50, 18], ⟨areaIndex (2,5,7), true, (30793/200000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (2,5,7), true, (30793/200000)⟩, ⟨areaIndex (3,5,8), true, (124473/1000000)⟩, ⟨areaIndex (0,3,6), true, (85153/500000)⟩, ⟨areaIndex (0,2,5), true, (311313/1000000)⟩, ⟨areaIndex (0,2,4), true, (196937/1000000)⟩, ⟨areaIndex (4,5,7), false, (17393/100000)⟩, ⟨areaIndex (2,5,6), false, (13157/31250)⟩, ⟨areaIndex (4,5,6), false, (85047/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [66, 37, 59, 47, 12], ⟨areaIndex (0,4,5), true, (388461/1000000)⟩⟩, ⟨.polynomial 9, [67, 35, 62, 43, 20], ⟨areaIndex (3,5,7), true, (223773/1000000)⟩⟩, ⟨.polynomial 10, [1, 36, 63, 41, 7], ⟨areaIndex (0,5,1), true, (356889/1000000)⟩⟩, ⟨.polynomial 11, [2, 33, 64, 40, 8], ⟨areaIndex (0,5,9), true, (356889/1000000)⟩⟩, ⟨.polynomial 12, [58, 37, 55, 41, 14], ⟨areaIndex (2,5,9), true, (107683/250000)⟩⟩, ⟨.polynomial 13, [52, 38, 47, 42, 17], ⟨areaIndex (4,5,1), true, (343647/1000000)⟩⟩, ⟨.polynomial 14, [53, 37, 47, 43, 18], ⟨areaIndex (4,5,6), true, (110403/500000)⟩⟩, ⟨.polynomial 15, [19, 12, 54, 37, 44], ⟨areaIndex (3,5,7), false, (21537/62500)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (3,5,7), false, (21537/62500)⟩, ⟨areaIndex (4,5,6), true, (110403/500000)⟩, ⟨areaIndex (4,5,1), true, (343647/1000000)⟩, ⟨areaIndex (2,5,9), true, (107683/250000)⟩, ⟨areaIndex (0,5,9), true, (356889/1000000)⟩, ⟨areaIndex (0,5,1), true, (356889/1000000)⟩, ⟨areaIndex (3,5,7), true, (223773/1000000)⟩, ⟨areaIndex (0,4,5), true, (388461/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [2, 40, 1, 42, 13], ⟨areaIndex (5,1,6), true, (301811/1000000)⟩⟩, ⟨.polynomial 17, [24, 19, 62, 43, 60], ⟨areaIndex (4,1,7), false, (293439/1000000)⟩⟩, ⟨.polynomial 18, [56, 1, 50, 4, 23], ⟨areaIndex (4,1,6), true, (42969/200000)⟩⟩, ⟨.polynomial 19, [75, 2, 73, 0, 18], ⟨areaIndex (0,1,6), true, (56497/500000)⟩⟩, ⟨.polynomial 20, [56, 42, 10, 48, 17], ⟨areaIndex (3,7,9), true, (118089/500000)⟩⟩, ⟨.polynomial 20, [57, 43, 11, 49, 24], ⟨areaIndex (4,5,7), true, (6153/50000)⟩⟩, ⟨.polynomial 21, [66, 47, 63, 51, 30], ⟨areaIndex (4,1,9), true, (92277/500000)⟩⟩, ⟨.polynomial 22, [46, 85, 63, 81, 10, 17, 37], ⟨areaIndex (2,5,6), true, (105199/500000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (2,5,6), true, (105199/500000)⟩, ⟨areaIndex (4,1,9), true, (92277/500000)⟩, ⟨areaIndex (4,5,7), true, (6153/50000)⟩, ⟨areaIndex (3,7,9), true, (118089/500000)⟩, ⟨areaIndex (0,1,6), true, (56497/500000)⟩, ⟨areaIndex (4,1,6), true, (42969/200000)⟩, ⟨areaIndex (4,1,7), false, (293439/1000000)⟩, ⟨areaIndex (5,1,6), true, (301811/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [72, 80, 56, 20, 66, 83, 36], ⟨areaIndex (2,3,6), true, (22437/200000)⟩⟩, ⟨.polynomial 24, [67, 13, 65, 14, 66, 79, 45], ⟨areaIndex (1,6,9), true, (72369/500000)⟩⟩, ⟨.polynomial 25, [56, 20, 19, 82, 61, 80, 32], ⟨areaIndex (0,6,8), true, (66923/500000)⟩⟩, ⟨.polynomial 26, [48, 83, 55, 7, 4, 77, 9], ⟨areaIndex (0,6,9), true, (1934/15625)⟩⟩, ⟨.polynomial 27, [18, 69, 50, 76, 7, 71, 35], ⟨areaIndex (3,5,9), true, (100157/200000)⟩⟩, ⟨.polynomial 28, [7, 70, 51, 74, 57, 72, 36], ⟨areaIndex (4,5,9), true, (294893/1000000)⟩⟩, ⟨.polynomial 29, [64, 70, 55, 5, 1, 72, 28], ⟨areaIndex (3,1,9), true, (74193/250000)⟩⟩, ⟨.polynomial 30, [22, 63, 85, 69, 87, 65, 47], ⟨areaIndex (4,5,6), true, (247517/1000000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (4,5,6), true, (247517/1000000)⟩, ⟨areaIndex (3,1,9), true, (74193/250000)⟩, ⟨areaIndex (4,5,9), true, (294893/1000000)⟩, ⟨areaIndex (3,5,9), true, (100157/200000)⟩, ⟨areaIndex (0,6,9), true, (1934/15625)⟩, ⟨areaIndex (0,6,8), true, (66923/500000)⟩, ⟨areaIndex (1,6,9), true, (72369/500000)⟩, ⟨areaIndex (2,3,6), true, (22437/200000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 30, [23, 64, 86, 70, 88, 66, 31], ⟨areaIndex (0,3,1), true, (176729/500000)⟩⟩, ⟨.polynomial 31, [24, 2, 3, 0, 21, 71, 38], ⟨areaIndex (0,4,9), true, (117143/250000)⟩⟩, ⟨.polynomial 32, [2, 3, 57, 72, 4, 66, 39], ⟨areaIndex (4,6,9), true, (141409/500000)⟩⟩, ⟨.polynomial 33, [13, 4, 57, 73, 63, 69, 36], ⟨areaIndex (3,1,7), true, (104671/250000)⟩⟩, ⟨.polynomial 34, [25, 64, 62, 2, 89, 13, 37], ⟨areaIndex (0,1,7), true, (260971/1000000)⟩⟩, ⟨.polynomial 35, [20, 65, 61, 14, 63, 2, 38], ⟨areaIndex (1,6,7), true, (24843/125000)⟩⟩, ⟨.polynomial 36, [76, 62, 70, 16, 75, 64, 22], ⟨areaIndex (4,1,6), true, (46657/200000)⟩⟩, ⟨.polynomial 37, [32, 19, 91, 71, 96, 22, 56], ⟨areaIndex (1,6,8), true, (11939/100000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (1,6,8), true, (11939/100000)⟩, ⟨areaIndex (4,1,6), true, (46657/200000)⟩, ⟨areaIndex (1,6,7), true, (24843/125000)⟩, ⟨areaIndex (0,1,7), true, (260971/1000000)⟩, ⟨areaIndex (3,1,7), true, (104671/250000)⟩, ⟨areaIndex (4,6,9), true, (141409/500000)⟩, ⟨areaIndex (0,4,9), true, (117143/250000)⟩, ⟨areaIndex (0,3,1), true, (176729/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 38, [86, 61, 83, 68, 85, 62, 42], ⟨areaIndex (2,7,9), true, (272841/1000000)⟩⟩, ⟨.polynomial 39, [80, 62, 75, 69, 79, 63, 43], ⟨areaIndex (3,7,9), true, (10213/40000)⟩⟩, ⟨.polynomial 40, [95, 5, 68], ⟨areaIndex (0,5,1), true, (446971/1000000)⟩⟩, ⟨.polynomial 41, [18, 85, 75], ⟨areaIndex (2,3,1), true, (59637/200000)⟩⟩, ⟨.polynomial 42, [36, 3, 66], ⟨areaIndex (2,5,9), true, (259903/500000)⟩⟩, ⟨.polynomial 43, [87, 85, 19], ⟨areaIndex (2,1,9), true, (165369/500000)⟩⟩, ⟨.polynomial 44, [53, 5, 46], ⟨areaIndex (2,1,9), false, (93993/200000)⟩⟩, ⟨.polynomial 45, [37, 11, 73], ⟨areaIndex (3,5,1), true, (735457/1000000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (3,5,1), true, (735457/1000000)⟩, ⟨areaIndex (2,1,9), false, (93993/200000)⟩, ⟨areaIndex (2,1,9), true, (165369/500000)⟩, ⟨areaIndex (2,5,9), true, (259903/500000)⟩, ⟨areaIndex (2,3,1), true, (59637/200000)⟩, ⟨areaIndex (0,5,1), true, (446971/1000000)⟩, ⟨areaIndex (3,7,9), true, (10213/40000)⟩, ⟨areaIndex (2,7,9), true, (272841/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 46, [38, 6, 70], ⟨areaIndex (3,5,9), true, (286049/500000)⟩⟩, ⟨.polynomial 47, [27, 77, 71], ⟨areaIndex (4,5,9), true, (15453/50000)⟩⟩, ⟨.polynomial 48, [76, 74, 12], ⟨areaIndex (5,1,6), true, (48093/125000)⟩⟩, ⟨.polynomial 49, [8], ⟨areaIndex (0,3,1), true, (446971/1000000)⟩⟩, ⟨.polynomial 50, [], ⟨areaIndex (0,1,9), false, (249/1000)⟩⟩, ⟨.polynomial 51, [], ⟨areaIndex (0,2,1), false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [73, 94, 26, 115, 112, 103, 5], ⟨areaIndex (3,5,6), true, (408319/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [72, 0, 109, 49, 3, 12], ⟨areaIndex (0,1,6), true, (8683/62500)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (0,1,6), true, (8683/62500)⟩, ⟨areaIndex (3,5,6), true, (408319/1000000)⟩, ⟨areaIndex (0,2,1), false, (249/1000)⟩, ⟨areaIndex (0,1,9), false, (249/1000)⟩, ⟨areaIndex (0,3,1), true, (446971/1000000)⟩, ⟨areaIndex (5,1,6), true, (48093/125000)⟩, ⟨areaIndex (4,5,9), true, (15453/50000)⟩, ⟨areaIndex (3,5,9), true, (286049/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 3,5, false⟩, [67, 82, 19, 109, 114, 8], ⟨areaIndex (3,5,7), true, (224523/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [67, 17, 30, 1, 119, 13, 104], ⟨areaIndex (2,3,6), true, (8207/62500)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 1,9, true⟩, [67, 7, 100, 34, 12, 83], ⟨areaIndex (1,6,9), true, (171367/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,5, false⟩, [12, 0, 99, 101, 102, 14], ⟨areaIndex (2,5,6), true, (60049/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,5, false⟩, [13, 1, 100, 102, 109, 12, 11], ⟨areaIndex (3,5,6), true, (411353/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,1, true⟩, [14, 2, 101, 103, 70, 86], ⟨areaIndex (5,1,6), false, (230381/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,6, true⟩, [66, 84, 20, 5, 4, 2, 102], ⟨areaIndex (2,6,7), true, (157847/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 4,5, false⟩, [67, 85, 21, 6, 102, 13], ⟨areaIndex (4,5,7), true, (13177/100000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (4,5,7), true, (13177/100000)⟩, ⟨areaIndex (2,6,7), true, (157847/1000000)⟩, ⟨areaIndex (5,1,6), false, (230381/500000)⟩, ⟨areaIndex (3,5,6), true, (411353/1000000)⟩, ⟨areaIndex (2,5,6), true, (60049/250000)⟩, ⟨areaIndex (1,6,9), true, (171367/1000000)⟩, ⟨areaIndex (2,3,6), true, (8207/62500)⟩, ⟨areaIndex (3,5,7), true, (224523/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 3,5, true⟩, [65, 86, 92, 0, 103, 68], ⟨areaIndex (3,5,7), false, (26711/100000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,1, true⟩, [66, 87, 93, 1, 103, 17, 34], ⟨areaIndex (3,1,7), true, (115473/250000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [67, 88, 94, 2, 27, 15, 7], ⟨areaIndex (1,6,7), true, (121249/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,5, false⟩, [5, 0, 91, 93, 19, 6], ⟨areaIndex (3,5,7), true, (231471/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,1, false⟩, [6, 1, 92, 94, 73, 100], ⟨areaIndex (3,1,7), false, (486389/1000000)⟩⟩, ⟨.polynomial 52, [111, 6, 2], ⟨areaIndex (2,1,7), true, (98669/200000)⟩⟩, ⟨.polynomial 52, [77, 112, 3], ⟨areaIndex (2,6,7), false, (33657/200000)⟩⟩, ⟨.polynomial 52, [78, 113, 8], ⟨areaIndex (1,6,7), false, (31617/125000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (1,6,7), false, (31617/125000)⟩, ⟨areaIndex (2,6,7), false, (33657/200000)⟩, ⟨areaIndex (2,1,7), true, (98669/200000)⟩, ⟨areaIndex (3,1,7), false, (486389/1000000)⟩, ⟨areaIndex (3,5,7), true, (231471/1000000)⟩, ⟨areaIndex (1,6,7), true, (121249/500000)⟩, ⟨areaIndex (3,1,7), true, (115473/250000)⟩, ⟨areaIndex (3,5,7), false, (26711/100000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 53, [4, 6, 98], ⟨areaIndex (3,5,1), true, (786363/1000000)⟩⟩, ⟨.polynomial 54, [115, 32, 3, 113, 2], ⟨areaIndex (2,1,9), true, (21171/50000)⟩⟩, ⟨.polynomial 55, [78, 5, 1, 32, 6], ⟨areaIndex (3,1,9), false, (116467/250000)⟩⟩, ⟨.polynomial 9, [133, 101, 128, 2, 10], ⟨areaIndex (0,5,1), true, (528149/1000000)⟩⟩, ⟨.polynomial 56, [0, 2, 23, 85, 22], ⟨areaIndex (5,1,9), true, (26271/250000)⟩⟩, ⟨.polynomial 57, [86, 2, 3, 4, 0], ⟨areaIndex (2,3,1), false, (347173/1000000)⟩⟩, ⟨.polynomial 58, [120, 12, 8, 110, 6], ⟨areaIndex (2,3,1), true, (351223/1000000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (2,3,1), true, (351223/1000000)⟩, ⟨areaIndex (2,3,1), false, (347173/1000000)⟩, ⟨areaIndex (5,1,9), true, (26271/250000)⟩, ⟨areaIndex (0,5,1), true, (528149/1000000)⟩, ⟨areaIndex (3,1,9), false, (116467/250000)⟩, ⟨areaIndex (2,1,9), true, (21171/50000)⟩, ⟨areaIndex (3,5,1), true, (786363/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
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
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9))) : False := by
  have hs := signs_hold p hc hbox hEHQ hACP hAEP hBHP hBPS hCQS hEQS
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
  exact false_of_endpoints (index := areaIndex (2,3,1))
    (l := 0) (u := 1) (low := (351223/1000000)) (high := (347173/1000000))
    hstate9 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 5)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9))) : False := by
  have hbox := BoundsRmppmm.bounds_hold p hc hEHQ hACP hAEP hBHP hBPS
  exact Stage0.excluded p hc hbox hEHQ hACP hAEP hBHP hBPS hCQS hEQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_FS.Rmppmmpp
