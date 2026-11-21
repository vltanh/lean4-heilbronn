module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RESH
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RESHBoundsRmmppp

/-! The scalar contradiction of the RE/SH route Rmmpppmmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_SH.Rmmpppmmm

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

open UpperSigns.RE_SH (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (4,1,6) true, Bracket.fact (8,9,6) false, Bracket.fact (6,9,3) true, Bracket.fact (6,9,2) true, Bracket.fact (7,8,9) true, Bracket.fact (6,2,8) true, Bracket.fact (3,7,9) false, Bracket.fact (6,0,8) true, Bracket.fact (2,7,5) false, Bracket.fact (2,6,4) false, Bracket.fact (5,7,8) true, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (2,5,6) false, Bracket.fact (2,7,9) false, Bracket.fact (3,5,6) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 6)
    (hbox : BoundsRmmppp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) true :: Bracket.fact (0,7,9) true :: Bracket.fact (2,5,6) false :: Bracket.fact (2,7,9) false :: Bracket.fact (3,5,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) false hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) false hCFP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-13999136133/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,6) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-18452023077/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,3,7) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,4,7) true) := by
    apply Bracket.fact_intro (0,4,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 0 4 7 false
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((4852618167/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,4,7) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((60133948641/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,6,9) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-108916002013/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (0,7,8) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-66496541547/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,4,7) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-53161527083/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((6837457371/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,1,7) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-60727259073/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,7,8) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((91189/1000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (3,5,7) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((14215802981/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (5,7,8) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  let tb19 := (Bracket.fact (6,9,3) true) :: (Bracket.fact (6,9,2) true) :: (Bracket.fact (7,8,9) true) :: (Bracket.fact (6,2,8) true) :: (Bracket.fact (3,7,9) false) :: (Bracket.fact (6,0,8) true) :: (Bracket.fact (2,7,5) false) :: (Bracket.fact (2,6,4) false) :: tb11
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .hull 5, .central false, .hull 4, false, false⟩, ⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨3, .hull 5, .central false, .hull 4, false, true⟩, ⟨6, .hull 4, .central true, .hull 3, false, false⟩, ⟨3, .hull 6, .central false, .hull 4, false, true⟩, ⟨6, .hull 5, .central true, .hull 3, false, true⟩, ⟨1, .hull 5, .central false, .hull 4, false, true⟩, ⟨2, .hull 4, .central false, .hull 3, false, true⟩]) ht11 (by rfl)
  have hf19 : SFact.Holds W (Bracket.fact (8,9,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 3) (V 6) (V 7) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 7 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 3) (j := 6) (k := 7) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.2.2.2.2.2.2.2
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 8 9 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,6)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (1,8,6)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (8,9,6) false
    exact h
  let tb20 := (Bracket.fact (8,9,6) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    have hout : ¬ InTriangle (W 6) (V 7) (V 4) (V 6) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 7 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 4 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hfar hnear
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 1 4 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,9,6)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (9,1,6)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (4,1,6) true
    change 0 < sarea (W 4) (W 1) (W 6)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb21 := (Bracket.fact (4,1,6) true) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  exact ht21

def seeds : List Endpoint := [⟨158, false, (825212458953/1000000000000)⟩, ⟨489, false, (166129968361/250000000000)⟩, ⟨149, false, (27055378927/50000000000)⟩, ⟨458, false, (47347074973/125000000000)⟩, ⟨145, false, (113057984499/200000000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (46909/100000)⟩, ⟨135, false, (867571/1000000)⟩, ⟨349, false, (12589411207/15625000000)⟩, ⟨134, false, (42482974927/50000000000)⟩, ⟨345, false, (46909/100000)⟩, ⟨129, false, (54839494713/100000000000)⟩, ⟨249, false, (875981/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (218733/250000)⟩, ⟨59, false, (1270619997/1953125000)⟩, ⟨15, false, (325280997743/500000000000)⟩, ⟨49, false, (418888077819/500000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (206923610987/250000000000)⟩, ⟨38, false, (393401350097/1000000000000)⟩, ⟨35, false, (867571/1000000)⟩, ⟨34, false, (47254015443/62500000000)⟩, ⟨29, false, (273408197/500000000)⟩, ⟨28, false, (354782865959/1000000000000)⟩, ⟨25, false, (798780791/1250000000)⟩, ⟨24, false, (36439862421/62500000000)⟩, ⟨23, false, (4199907/19531250)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (53091/100000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (86942015501/200000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨289, true, (71431554539/500000000000)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (327672421301/1000000000000)⟩, ⟨249, true, (386463912789/1000000000000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (91819364747/200000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨89, true, (33904879777/100000000000)⟩, ⟨79, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨58, true, (378259672427/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨49, true, (347/500)⟩, ⟨47, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (53091/100000)⟩, ⟨34, true, (14206378709/50000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRmmppp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (825212458953/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((825212458953/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,8,9) false (166129968361/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((166129968361/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (27055378927/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((27055378927/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,8) true (47347074973/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 4 5 8 true
              [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), (1,[]), (1,[3, 10])] ((47347074973/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (113057984499/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((113057984499/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,8) false (46909/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((46909/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (867571/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((867571/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (12589411207/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((12589411207/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (42482974927/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((42482974927/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (46909/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((46909/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (54839494713/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((54839494713/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (875981/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((875981/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,8,9) true (218733/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((218733/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (1270619997/1953125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((1270619997/1953125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (325280997743/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((325280997743/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (418888077819/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((418888077819/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,9) true (206923610987/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((206923610987/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (393401350097/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((393401350097/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (867571/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((867571/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (47254015443/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((47254015443/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (273408197/500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((273408197/500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (354782865959/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((354782865959/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (798780791/1250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((798780791/1250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (36439862421/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((36439862421/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,3) true (4199907/19531250) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 0 2 3 true
              [(-1,[0, 1]), (1,[0, 2])] ((4199907/19531250))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (53091/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-53091/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (86942015501/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-86942015501/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,8,9) true (71431554539/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 2 8 9 false
              [(-1,[10, 13]), (1,[1, 13]), (1,[11, 12]), (-1,[1, 11])] ((-71431554539/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (327672421301/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-327672421301/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (386463912789/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-386463912789/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (91819364747/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-91819364747/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,8,9) true (33904879777/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 0 8 9 false
              [(-1,[10, 13]), (1,[0, 10]), (1,[11, 12]), (-1,[0, 12])] ((-33904879777/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (378259672427/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-378259672427/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (53091/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-53091/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (14206378709/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-14206378709/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,9) 7
def clause : Clause := [[(1,[29]), (-1,[27]), (-1,[279]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,4,9⟩
def clause : Clause := [[(-1,[23, 49]), (1,[24, 39]), (-1,[29, 34])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,2,3,5,9⟩
def clause : Clause := [[(-1,[23, 59]), (1,[25, 39]), (-1,[29, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,0,3,8,9⟩
def clause : Clause := [[(-1,[23, 289]), (1,[28, 239]), (-1,[29, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,0,3,8,9⟩
def clause : Clause := [[(-1,[34, 489]), (1,[48, 349]), (-1,[49, 348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,0,3,4,9⟩
def clause : Clause := [[(-1,[35, 459]), (1,[45, 359]), (-1,[59, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,0,3,1,6⟩
def clause : Clause := [[(-1,[35, 156]), (-1,[15, 356]), (1,[56, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(-1,[35, 157]), (1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,2,4,5,7⟩
def clause : Clause := [[(-1,[124, 157]), (-1,[125, 147]), (1,[127, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨7,0,2,4,9⟩
def clause : Clause := [[(1,[27, 479]), (-1,[47, 279]), (-1,[79, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨9,0,2,4,5⟩
def clause : Clause := [[(-1,[29, 459]), (1,[49, 259]), (-1,[59, 249])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨9,0,2,4,7⟩
def clause : Clause := [[(1,[29, 479]), (-1,[49, 279]), (-1,[79, 249])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨9,0,4,5,8⟩
def clause : Clause := [[(1,[49, 589]), (-1,[59, 489]), (-1,[89, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 2 3 4 5 6
def clause : Clause := [[(1,[345, 26]), (-1,[456, 23]), (-1,[356, 24]), (-1,[346, 25])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 4 3 5 1 6
def clause : Clause := [[(-1,[135, 46]), (-1,[156, 34]), (1,[136, 45]), (-1,[356, 14])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 4 3 5 6 7
def clause : Clause := [[(-1,[356, 47]), (-1,[567, 34]), (1,[367, 45]), (-1,[357, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 4 3 5 6 9
def clause : Clause := [[(-1,[356, 49]), (-1,[569, 34]), (1,[369, 45]), (-1,[359, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 4 1 6 8 9
def clause : Clause := [[(1,[168, 49]), (-1,[689, 14]), (-1,[189, 46]), (-1,[169, 48])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 6 0 4 5 9
def clause : Clause := [[(1,[45, 269]), (-1,[459, 26]), (-1,[59, 246]), (-1,[49, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 9 4 5 1 7
def clause : Clause := [[(-1,[145, 279]), (-1,[157, 249]), (-1,[147, 259]), (1,[457, 129])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 9 5 1 6 7
def clause : Clause := [[(-1,[156, 279]), (-1,[167, 259]), (1,[567, 129]), (-1,[157, 269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 5 0 2 7 9
def clause : Clause := [[(-1,[27, 359]), (-1,[279, 35]), (-1,[79, 235]), (1,[29, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 5 0 4 1 6
def clause : Clause := [[(-1,[14, 356]), (-1,[146, 35]), (1,[16, 345]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 5 0 4 6 7
def clause : Clause := [[(-1,[46, 357]), (-1,[467, 35]), (1,[67, 345]), (-1,[47, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 5 0 4 6 8
def clause : Clause := [[(-1,[46, 358]), (-1,[468, 35]), (1,[68, 345]), (-1,[48, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 5 2 4 6 7
def clause : Clause := [[(-1,[246, 357]), (-1,[467, 235]), (1,[267, 345]), (-1,[247, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 4 1 0 2 7 9
def clause : Clause := [[(1,[27, 149]), (-1,[279, 14]), (-1,[79, 124]), (-1,[29, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 4 1 2 3 5 6
def clause : Clause := [[(-1,[235, 146]), (-1,[356, 124]), (1,[256, 134]), (-1,[236, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 4 1 2 5 7 9
def clause : Clause := [[(1,[257, 149]), (-1,[579, 124]), (-1,[279, 145]), (-1,[259, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 7 9 0 2 3 5
def clause : Clause := [[(-1,[23, 579]), (-1,[235, 79]), (-1,[35, 279]), (1,[25, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,2,7,9)
def clause : Clause := [[(-1,[27]), (-1,[79]), (1,[29]), (-1,[279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(1,[45]), (-1,[56]), (-1,[46]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,4,6,7)
def clause : Clause := [[(-1,[46]), (-1,[67]), (1,[47]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (4,1,6,8)
def clause : Clause := [[(-1,[146]), (-1,[468]), (1,[148]), (-1,[168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.quad (4,5,1,8) [6, 7] true
def clause : Clause := [(rel.index facts true).getD []]
end C46

namespace C47
def rel : Relation := Relation.supportPent (9,6,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C47

namespace C48
def rel : Relation := Relation.supportPent (5,2,3,8,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C48

namespace C49
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C49

namespace C50
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C50

namespace C51
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C51

namespace C52
def terms : SignedPoly := earSupportTerms (0,7,4,8,3) false (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C52

namespace C53
def rel : Relation := Relation.fan (0,3,9) 7
def clause : Clause := [[(1,[39]), (-1,[37]), (-1,[379]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (0,4,1) 6
def clause : Clause := [[(1,[14]), (-1,[46]), (-1,[146]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (0,6,9) 7
def clause : Clause := [[(1,[69]), (-1,[67]), (-1,[679]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (0,8,9) 7
def clause : Clause := [[(1,[89]), (-1,[78]), (-1,[789]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (4,7,8) 6
def clause : Clause := [[(1,[478]), (-1,[467]), (-1,[678]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (4,8,9) 6
def clause : Clause := [[(1,[489]), (-1,[468]), (-1,[689]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨0,3,4,6,9⟩
def clause : Clause := [[(-1,[34, 69]), (1,[36, 49]), (-1,[39, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨3,0,2,5,1⟩
def clause : Clause := [[(-1,[23, 135]), (1,[35, 123]), (-1,[13, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨3,0,2,8,9⟩
def clause : Clause := [[(-1,[23, 389]), (1,[38, 239]), (-1,[39, 238])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨3,0,4,8,9⟩
def clause : Clause := [[(1,[34, 389]), (-1,[38, 349]), (-1,[39, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨3,5,1,6,8⟩
def clause : Clause := [[(-1,[135, 368]), (-1,[356, 138]), (1,[358, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨4,0,2,6,7⟩
def clause : Clause := [[(-1,[24, 467]), (-1,[46, 247]), (1,[47, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨4,0,3,6,7⟩
def clause : Clause := [[(-1,[34, 467]), (-1,[46, 347]), (1,[47, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨4,0,3,7,8⟩
def clause : Clause := [[(-1,[34, 478]), (-1,[47, 348]), (1,[48, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨4,2,3,7,8⟩
def clause : Clause := [[(-1,[234, 478]), (-1,[247, 348]), (1,[248, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨5,0,3,6,9⟩
def clause : Clause := [[(-1,[35, 569]), (1,[56, 359]), (-1,[59, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨1,0,4,5,7⟩
def clause : Clause := [[(-1,[14, 157]), (-1,[15, 147]), (1,[17, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨6,0,4,5,7⟩
def clause : Clause := [[(-1,[46, 567]), (-1,[56, 467]), (1,[67, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨9,0,2,3,7⟩
def clause : Clause := [[(1,[29, 379]), (-1,[39, 279]), (-1,[79, 239])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 2 7 0 4 5 9
def clause : Clause := [[(-1,[45, 279]), (-1,[459, 27]), (-1,[59, 247]), (1,[49, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 2 8 0 3 4 1
def clause : Clause := [[(1,[34, 128]), (-1,[134, 28]), (-1,[14, 238]), (-1,[13, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 2 8 0 3 4 9
def clause : Clause := [[(1,[34, 289]), (-1,[349, 28]), (-1,[49, 238]), (-1,[39, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 2 8 3 5 1 6
def clause : Clause := [[(-1,[135, 268]), (-1,[156, 238]), (1,[136, 258]), (-1,[356, 128])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 4 1 2 3 6 9
def clause : Clause := [[(-1,[236, 149]), (-1,[369, 124]), (1,[269, 134]), (-1,[239, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 4 7 0 3 5 8
def clause : Clause := [[(-1,[35, 478]), (-1,[358, 47]), (1,[58, 347]), (-1,[38, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 5 6 0 3 4 1
def clause : Clause := [[(-1,[34, 156]), (1,[134, 56]), (-1,[14, 356]), (-1,[13, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 1 7 0 3 5 6
def clause : Clause := [[(-1,[35, 167]), (-1,[356, 17]), (1,[56, 137]), (-1,[36, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 1 7 0 4 8 9
def clause : Clause := [[(-1,[48, 179]), (-1,[489, 17]), (-1,[89, 147]), (1,[49, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 7 9 0 2 5 8
def clause : Clause := [[(1,[25, 789]), (-1,[258, 79]), (-1,[58, 279]), (-1,[28, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.affine (0,3,7,9)
def clause : Clause := [[(-1,[37]), (-1,[79]), (1,[39]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.affine (3,4,5,6)
def clause : Clause := [[(1,[345]), (-1,[356]), (-1,[346]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.supportPent (0,2,3,6,9) true
def clause : Clause := [(rel.index facts true).getD []]
end C100

namespace C101
def rel : Relation := Relation.supportPent (0,2,3,8,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C101

namespace C102
def rel : Relation := Relation.supportPent (0,3,8,6,9) true
def clause : Clause := [(rel.index facts true).getD []]
end C102

namespace C103
def rel : Relation := Relation.fan (0,4,5) 6
def clause : Clause := [[(1,[45]), (-1,[46]), (-1,[456]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.fan (2,1,9) 7
def clause : Clause := [[(1,[129]), (-1,[127]), (-1,[179]), (-1,[279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.fan (3,4,5) 6
def clause : Clause := [[(1,[345]), (-1,[346]), (-1,[456]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [[(1,[134]), (-1,[346]), (-1,[146]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.plucker ⟨0,2,4,5,9⟩
def clause : Clause := [[(-1,[24, 59]), (1,[25, 49]), (-1,[29, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.plucker ⟨3,0,4,1,8⟩
def clause : Clause := [[(1,[34, 138]), (-1,[13, 348]), (-1,[38, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.plucker ⟨3,2,4,5,8⟩
def clause : Clause := [[(1,[234, 358]), (-1,[235, 348]), (-1,[238, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.plucker ⟨4,0,6,7,8⟩
def clause : Clause := [[(-1,[46, 478]), (1,[47, 468]), (-1,[48, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.plucker ⟨4,0,6,7,9⟩
def clause : Clause := [[(-1,[46, 479]), (1,[47, 469]), (-1,[49, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.plucker ⟨5,2,3,1,6⟩
def clause : Clause := [[(-1,[235, 156]), (-1,[125, 356]), (1,[256, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.plucker ⟨1,0,3,4,8⟩
def clause : Clause := [[(-1,[13, 148]), (-1,[14, 138]), (1,[18, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.plucker ⟨6,0,2,5,1⟩
def clause : Clause := [[(-1,[26, 156]), (1,[56, 126]), (-1,[16, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.plucker ⟨6,0,3,5,1⟩
def clause : Clause := [[(-1,[36, 156]), (1,[56, 136]), (-1,[16, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.plucker ⟨6,2,3,5,1⟩
def clause : Clause := [[(-1,[236, 156]), (1,[256, 136]), (-1,[126, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.six 0 4 2 5 1 6
def clause : Clause := [[(-1,[125, 46]), (-1,[156, 24]), (1,[126, 45]), (-1,[256, 14])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.six 2 8 3 4 5 1
def clause : Clause := [[(-1,[345, 128]), (-1,[145, 238]), (-1,[135, 248]), (1,[134, 258])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.six 2 9 3 5 1 6
def clause : Clause := [[(1,[135, 269]), (-1,[156, 239]), (-1,[136, 259]), (-1,[356, 129])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.six 3 1 0 4 8 9
def clause : Clause := [[(-1,[48, 139]), (-1,[489, 13]), (1,[89, 134]), (-1,[49, 138])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.six 4 7 0 3 8 9
def clause : Clause := [[(-1,[38, 479]), (-1,[389, 47]), (1,[89, 347]), (-1,[39, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.six 1 7 0 2 5 6
def clause : Clause := [[(-1,[25, 167]), (-1,[256, 17]), (1,[56, 127]), (-1,[26, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.six 6 8 0 3 4 1
def clause : Clause := [[(-1,[34, 168]), (1,[134, 68]), (-1,[14, 368]), (-1,[13, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.six 7 8 0 3 4 1
def clause : Clause := [[(-1,[34, 178]), (1,[134, 78]), (-1,[14, 378]), (-1,[13, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.affine (0,2,3,9)
def clause : Clause := [[(1,[23]), (1,[39]), (-1,[29]), (-1,[239])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(1,[36]), (1,[69]), (-1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.affine (2,1,7,9)
def clause : Clause := [[(-1,[127]), (-1,[279]), (1,[129]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.affine (4,6,7,8)
def clause : Clause := [[(-1,[467]), (1,[478]), (-1,[468]), (-1,[678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C132

namespace C133
def rel : Relation := Relation.supportPent (6,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C133

namespace C134
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C134

namespace C135
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [[(1,[135]), (-1,[357]), (-1,[157]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C135

namespace C136
def rel : Relation := Relation.plucker ⟨3,0,2,4,1⟩
def clause : Clause := [[(-1,[23, 134]), (1,[34, 123]), (-1,[13, 234])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C136

namespace C137
def rel : Relation := Relation.plucker ⟨3,0,4,7,8⟩
def clause : Clause := [[(1,[34, 378]), (-1,[37, 348]), (-1,[38, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C137

namespace C138
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C138

namespace C139
def rel : Relation := Relation.plucker ⟨3,2,5,1,6⟩
def clause : Clause := [[(1,[235, 136]), (-1,[123, 356]), (-1,[236, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C139

namespace C140
def rel : Relation := Relation.plucker ⟨4,0,1,7,8⟩
def clause : Clause := [[(-1,[14, 478]), (1,[47, 148]), (-1,[48, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C140

namespace C141
def rel : Relation := Relation.plucker ⟨7,0,3,4,8⟩
def clause : Clause := [[(-1,[37, 478]), (-1,[47, 378]), (1,[78, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C141

namespace C142
def rel : Relation := Relation.plucker ⟨7,0,4,1,8⟩
def clause : Clause := [[(1,[47, 178]), (-1,[17, 478]), (-1,[78, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C142

namespace C143
def rel : Relation := Relation.plucker ⟨9,0,2,7,8⟩
def clause : Clause := [[(1,[29, 789]), (-1,[79, 289]), (-1,[89, 279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C143

namespace C144
def rel : Relation := Relation.six 0 4 1 6 7 8
def clause : Clause := [[(-1,[167, 48]), (-1,[678, 14]), (-1,[178, 46]), (1,[168, 47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C144

namespace C145
def rel : Relation := Relation.six 0 7 3 5 1 6
def clause : Clause := [[(1,[135, 67]), (-1,[156, 37]), (-1,[136, 57]), (-1,[356, 17])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C145

namespace C146
def rel : Relation := Relation.six 2 8 0 4 6 9
def clause : Clause := [[(-1,[46, 289]), (-1,[469, 28]), (-1,[69, 248]), (1,[49, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C146

namespace C147
def rel : Relation := Relation.six 4 1 0 2 8 9
def clause : Clause := [[(-1,[28, 149]), (-1,[289, 14]), (1,[89, 124]), (-1,[29, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C147

namespace C148
def rel : Relation := Relation.six 4 1 0 3 5 8
def clause : Clause := [[(-1,[35, 148]), (-1,[358, 14]), (1,[58, 134]), (-1,[38, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C148

namespace C149
def rel : Relation := Relation.six 4 1 0 3 8 9
def clause : Clause := [[(-1,[38, 149]), (-1,[389, 14]), (1,[89, 134]), (-1,[39, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C149

namespace C150
def rel : Relation := Relation.six 4 6 0 2 8 9
def clause : Clause := [[(-1,[28, 469]), (-1,[289, 46]), (1,[89, 246]), (-1,[29, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C150

namespace C151
def rel : Relation := Relation.six 5 1 2 6 8 9
def clause : Clause := [[(-1,[268, 159]), (-1,[689, 125]), (-1,[289, 156]), (1,[269, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C151

namespace C152
def rel : Relation := Relation.six 5 1 3 6 7 9
def clause : Clause := [[(-1,[367, 159]), (1,[679, 135]), (-1,[379, 156]), (-1,[369, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C152

namespace C153
def rel : Relation := Relation.six 5 6 2 3 4 1
def clause : Clause := [[(-1,[234, 156]), (1,[134, 256]), (-1,[124, 356]), (-1,[123, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C153

namespace C154
def rel : Relation := Relation.six 1 6 0 2 8 9
def clause : Clause := [[(-1,[28, 169]), (-1,[289, 16]), (1,[89, 126]), (-1,[29, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C154

namespace C155
def rel : Relation := Relation.six 6 7 0 2 8 9
def clause : Clause := [[(-1,[28, 679]), (-1,[289, 67]), (1,[89, 267]), (-1,[29, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C155

namespace C156
def rel : Relation := Relation.six 7 9 0 2 3 8
def clause : Clause := [[(-1,[23, 789]), (-1,[238, 79]), (-1,[38, 279]), (1,[28, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C156

namespace C157
def rel : Relation := Relation.six 7 9 3 5 1 6
def clause : Clause := [[(1,[135, 679]), (-1,[156, 379]), (-1,[136, 579]), (-1,[356, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C157

namespace C158
def rel : Relation := Relation.affine (0,4,1,9)
def clause : Clause := [[(-1,[14]), (1,[19]), (1,[49]), (-1,[149])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C158

namespace C159
def rel : Relation := Relation.affine (4,6,8,9)
def clause : Clause := [[(-1,[468]), (1,[489]), (-1,[469]), (-1,[689])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C159

namespace C160
def rel : Relation := Relation.supportPent (0,2,3,6,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C160

namespace C161
def rel : Relation := Relation.supportPent (2,3,8,6,9) true
def clause : Clause := [(rel.index facts true).getD []]
end C161

namespace C162
def rel : Relation := Relation.plucker ⟨0,2,3,8,9⟩
def clause : Clause := [[(-1,[23, 89]), (1,[28, 39]), (-1,[29, 38])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C162

namespace C163
def rel : Relation := Relation.plucker ⟨0,2,4,8,9⟩
def clause : Clause := [[(1,[24, 89]), (-1,[28, 49]), (-1,[29, 48])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C163

namespace C164
def rel : Relation := Relation.plucker ⟨3,0,2,4,7⟩
def clause : Clause := [[(-1,[23, 347]), (1,[34, 237]), (-1,[37, 234])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C164

namespace C165
def rel : Relation := Relation.plucker ⟨3,2,4,1,9⟩
def clause : Clause := [[(-1,[234, 139]), (-1,[123, 349]), (1,[239, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C165

namespace C166
def rel : Relation := Relation.plucker ⟨3,2,4,7,8⟩
def clause : Clause := [[(1,[234, 378]), (-1,[237, 348]), (-1,[238, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C166

namespace C167
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C167

namespace C168
def rel : Relation := Relation.plucker ⟨4,2,3,1,9⟩
def clause : Clause := [[(-1,[234, 149]), (-1,[124, 349]), (1,[249, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C168

namespace C169
def rel : Relation := Relation.plucker ⟨7,0,2,3,9⟩
def clause : Clause := [[(1,[27, 379]), (-1,[37, 279]), (-1,[79, 237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C169

namespace C170
def rel : Relation := Relation.plucker ⟨7,0,1,6,8⟩
def clause : Clause := [[(-1,[17, 678]), (1,[67, 178]), (-1,[78, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C170

namespace C171
def rel : Relation := Relation.plucker ⟨7,3,4,8,9⟩
def clause : Clause := [[(1,[347, 789]), (-1,[378, 479]), (-1,[379, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C171

namespace C172
def rel : Relation := Relation.plucker ⟨9,0,2,6,8⟩
def clause : Clause := [[(-1,[29, 689]), (-1,[69, 289]), (1,[89, 269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C172

namespace C173
def rel : Relation := Relation.plucker ⟨9,0,3,4,8⟩
def clause : Clause := [[(-1,[39, 489]), (-1,[49, 389]), (1,[89, 349])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C173

namespace C174
def rel : Relation := Relation.six 0 3 2 4 8 9
def clause : Clause := [[(-1,[248, 39]), (-1,[489, 23]), (1,[289, 34]), (-1,[249, 38])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C174

namespace C175
def rel : Relation := Relation.six 0 7 3 6 8 9
def clause : Clause := [[(-1,[368, 79]), (-1,[689, 37]), (-1,[389, 67]), (1,[369, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C175

namespace C176
def rel : Relation := Relation.six 0 9 3 5 1 6
def clause : Clause := [[(1,[135, 69]), (-1,[156, 39]), (-1,[136, 59]), (-1,[356, 19])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C176

namespace C177
def rel : Relation := Relation.six 2 3 0 4 6 9
def clause : Clause := [[(-1,[46, 239]), (-1,[469, 23]), (-1,[69, 234]), (1,[49, 236])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C177

namespace C178
def rel : Relation := Relation.six 2 6 3 4 1 8
def clause : Clause := [[(1,[134, 268]), (-1,[148, 236]), (-1,[138, 246]), (-1,[348, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C178

namespace C179
def rel : Relation := Relation.six 2 8 0 3 4 7
def clause : Clause := [[(1,[34, 278]), (-1,[347, 28]), (-1,[47, 238]), (-1,[37, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C179

namespace C180
def rel : Relation := Relation.six 2 8 0 3 6 9
def clause : Clause := [[(1,[36, 289]), (-1,[369, 28]), (-1,[69, 238]), (-1,[39, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C180

namespace C181
def rel : Relation := Relation.six 3 4 0 1 6 8
def clause : Clause := [[(-1,[16, 348]), (-1,[168, 34]), (1,[68, 134]), (-1,[18, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C181

namespace C182
def rel : Relation := Relation.six 3 4 2 1 6 8
def clause : Clause := [[(-1,[126, 348]), (-1,[168, 234]), (1,[268, 134]), (-1,[128, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C182

namespace C183
def rel : Relation := Relation.six 3 7 0 6 8 9
def clause : Clause := [[(-1,[68, 379]), (-1,[689, 37]), (1,[89, 367]), (-1,[69, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C183

namespace C184
def rel : Relation := Relation.six 3 8 0 4 6 9
def clause : Clause := [[(-1,[46, 389]), (-1,[469, 38]), (-1,[69, 348]), (1,[49, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C184

namespace C185
def rel : Relation := Relation.six 4 1 0 2 7 8
def clause : Clause := [[(-1,[27, 148]), (-1,[278, 14]), (1,[78, 124]), (-1,[28, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C185

namespace C186
def rel : Relation := Relation.six 4 1 2 6 8 9
def clause : Clause := [[(-1,[268, 149]), (-1,[689, 124]), (-1,[289, 146]), (1,[269, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C186

namespace C187
def rel : Relation := Relation.six 4 1 3 6 8 9
def clause : Clause := [[(-1,[368, 149]), (-1,[689, 134]), (-1,[389, 146]), (1,[369, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C187

namespace C188
def rel : Relation := Relation.six 4 6 0 7 8 9
def clause : Clause := [[(1,[78, 469]), (-1,[789, 46]), (-1,[89, 467]), (-1,[79, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C188

namespace C189
def rel : Relation := Relation.six 5 1 0 2 6 9
def clause : Clause := [[(-1,[26, 159]), (-1,[269, 15]), (1,[69, 125]), (-1,[29, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C189

namespace C190
def rel : Relation := Relation.six 5 1 0 3 6 9
def clause : Clause := [[(-1,[36, 159]), (-1,[369, 15]), (1,[69, 135]), (-1,[39, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C190

namespace C191
def rel : Relation := Relation.six 5 1 3 7 8 9
def clause : Clause := [[(-1,[378, 159]), (1,[789, 135]), (-1,[389, 157]), (-1,[379, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C191

namespace C192
def rel : Relation := Relation.six 1 6 0 2 7 8
def clause : Clause := [[(-1,[27, 168]), (-1,[278, 16]), (1,[78, 126]), (-1,[28, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C192

namespace C193
def rel : Relation := Relation.six 1 6 0 2 7 9
def clause : Clause := [[(1,[27, 169]), (-1,[279, 16]), (-1,[79, 126]), (-1,[29, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C193

namespace C194
def rel : Relation := Relation.six 6 9 0 2 3 4
def clause : Clause := [[(-1,[23, 469]), (-1,[234, 69]), (1,[34, 269]), (-1,[24, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C194

namespace C195
def rel : Relation := Relation.six 6 9 0 3 4 1
def clause : Clause := [[(-1,[34, 169]), (1,[134, 69]), (-1,[14, 369]), (-1,[13, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C195

namespace C196
def rel : Relation := Relation.six 6 9 0 3 4 8
def clause : Clause := [[(-1,[34, 689]), (-1,[348, 69]), (1,[48, 369]), (-1,[38, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C196

namespace C197
def rel : Relation := Relation.six 6 9 2 3 4 1
def clause : Clause := [[(-1,[234, 169]), (1,[134, 269]), (-1,[124, 369]), (-1,[123, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C197

namespace C198
def rel : Relation := Relation.six 6 9 2 3 4 8
def clause : Clause := [[(-1,[234, 689]), (-1,[348, 269]), (1,[248, 369]), (-1,[238, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C198

namespace C199
def rel : Relation := Relation.six 7 9 0 2 3 4
def clause : Clause := [[(-1,[23, 479]), (-1,[234, 79]), (-1,[34, 279]), (1,[24, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C199

namespace C200
def rel : Relation := Relation.six 7 9 0 2 4 8
def clause : Clause := [[(1,[24, 789]), (-1,[248, 79]), (-1,[48, 279]), (-1,[28, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C200

namespace C201
def rel : Relation := Relation.six 7 9 0 3 4 5
def clause : Clause := [[(-1,[34, 579]), (-1,[345, 79]), (-1,[45, 379]), (1,[35, 479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C201

namespace C202
def rel : Relation := Relation.six 7 9 0 3 4 8
def clause : Clause := [[(1,[34, 789]), (-1,[348, 79]), (-1,[48, 379]), (-1,[38, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C202

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause, C137.clause, C138.clause, C139.clause, C140.clause, C141.clause, C142.clause, C143.clause, C144.clause, C145.clause, C146.clause, C147.clause, C148.clause, C149.clause, C150.clause, C151.clause, C152.clause, C153.clause, C154.clause, C155.clause, C156.clause, C157.clause, C158.clause, C159.clause, C160.clause, C161.clause, C162.clause, C163.clause, C164.clause, C165.clause, C166.clause, C167.clause, C168.clause, C169.clause, C170.clause, C171.clause, C172.clause, C173.clause, C174.clause, C175.clause, C176.clause, C177.clause, C178.clause, C179.clause, C180.clause, C181.clause, C182.clause, C183.clause, C184.clause, C185.clause, C186.clause, C187.clause, C188.clause, C189.clause, C190.clause, C191.clause, C192.clause, C193.clause, C194.clause, C195.clause, C196.clause, C197.clause, C198.clause, C199.clause, C200.clause, C201.clause, C202.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    quad_cost_clause p.domain hs (4,5,1,8) [6, 7] true (by decide +kernel),
    support_pent_clause p.domain hs (9,6,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,2,3,8,4) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C49.terms (by simpa [C49.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C50.terms (by
      have h := p.upper_area.1
      norm_num [C50.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C51.terms (by
      have h := p.upper_area.2
      norm_num [C51.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 0 7 4 8 3 false (66/125) (66/125) (38/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,7,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,7,4) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (7,4,8) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (7,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,2,3,6,9) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,2,3,8,7) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,3,8,6,9) true (by decide +kernel) (by decide +kernel),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel false (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel false (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel false (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel false (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel false (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel false (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel false (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel false (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel false (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel false (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel false (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel true (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel true (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel true (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel true (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel true (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel true (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel true (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel true (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel true (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (6,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    (by rw [← C134.index_eq]; exact equation_clause hs C134.rel true (by decide) (by decide +kernel)),
    (by rw [← C135.index_eq]; exact equation_clause hs C135.rel true (by decide) (by decide +kernel)),
    (by rw [← C136.index_eq]; exact equation_clause hs C136.rel false (by decide) (by decide +kernel)),
    (by rw [← C137.index_eq]; exact equation_clause hs C137.rel true (by decide) (by decide +kernel)),
    (by rw [← C138.index_eq]; exact equation_clause hs C138.rel true (by decide) (by decide +kernel)),
    (by rw [← C139.index_eq]; exact equation_clause hs C139.rel true (by decide) (by decide +kernel)),
    (by rw [← C140.index_eq]; exact equation_clause hs C140.rel true (by decide) (by decide +kernel)),
    (by rw [← C141.index_eq]; exact equation_clause hs C141.rel true (by decide) (by decide +kernel)),
    (by rw [← C142.index_eq]; exact equation_clause hs C142.rel true (by decide) (by decide +kernel)),
    (by rw [← C143.index_eq]; exact equation_clause hs C143.rel true (by decide) (by decide +kernel)),
    (by rw [← C144.index_eq]; exact equation_clause hs C144.rel true (by decide) (by decide +kernel)),
    (by rw [← C145.index_eq]; exact equation_clause hs C145.rel false (by decide) (by decide +kernel)),
    (by rw [← C146.index_eq]; exact equation_clause hs C146.rel false (by decide) (by decide +kernel)),
    (by rw [← C147.index_eq]; exact equation_clause hs C147.rel true (by decide) (by decide +kernel)),
    (by rw [← C148.index_eq]; exact equation_clause hs C148.rel false (by decide) (by decide +kernel)),
    (by rw [← C149.index_eq]; exact equation_clause hs C149.rel true (by decide) (by decide +kernel)),
    (by rw [← C150.index_eq]; exact equation_clause hs C150.rel true (by decide) (by decide +kernel)),
    (by rw [← C151.index_eq]; exact equation_clause hs C151.rel false (by decide) (by decide +kernel)),
    (by rw [← C152.index_eq]; exact equation_clause hs C152.rel true (by decide) (by decide +kernel)),
    (by rw [← C153.index_eq]; exact equation_clause hs C153.rel true (by decide) (by decide +kernel)),
    (by rw [← C154.index_eq]; exact equation_clause hs C154.rel false (by decide) (by decide +kernel)),
    (by rw [← C155.index_eq]; exact equation_clause hs C155.rel true (by decide) (by decide +kernel)),
    (by rw [← C156.index_eq]; exact equation_clause hs C156.rel true (by decide) (by decide +kernel)),
    (by rw [← C157.index_eq]; exact equation_clause hs C157.rel false (by decide) (by decide +kernel)),
    (by rw [← C158.index_eq]; exact equation_clause hs C158.rel false (by decide) (by decide +kernel)),
    (by rw [← C159.index_eq]; exact equation_clause hs C159.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,2,3,6,5) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,6,9) true (by decide +kernel) (by decide +kernel),
    (by rw [← C162.index_eq]; exact equation_clause hs C162.rel false (by decide) (by decide +kernel)),
    (by rw [← C163.index_eq]; exact equation_clause hs C163.rel true (by decide) (by decide +kernel)),
    (by rw [← C164.index_eq]; exact equation_clause hs C164.rel false (by decide) (by decide +kernel)),
    (by rw [← C165.index_eq]; exact equation_clause hs C165.rel false (by decide) (by decide +kernel)),
    (by rw [← C166.index_eq]; exact equation_clause hs C166.rel true (by decide) (by decide +kernel)),
    (by rw [← C167.index_eq]; exact equation_clause hs C167.rel false (by decide) (by decide +kernel)),
    (by rw [← C168.index_eq]; exact equation_clause hs C168.rel true (by decide) (by decide +kernel)),
    (by rw [← C169.index_eq]; exact equation_clause hs C169.rel true (by decide) (by decide +kernel)),
    (by rw [← C170.index_eq]; exact equation_clause hs C170.rel false (by decide) (by decide +kernel)),
    (by rw [← C171.index_eq]; exact equation_clause hs C171.rel true (by decide) (by decide +kernel)),
    (by rw [← C172.index_eq]; exact equation_clause hs C172.rel true (by decide) (by decide +kernel)),
    (by rw [← C173.index_eq]; exact equation_clause hs C173.rel true (by decide) (by decide +kernel)),
    (by rw [← C174.index_eq]; exact equation_clause hs C174.rel true (by decide) (by decide +kernel)),
    (by rw [← C175.index_eq]; exact equation_clause hs C175.rel true (by decide) (by decide +kernel)),
    (by rw [← C176.index_eq]; exact equation_clause hs C176.rel false (by decide) (by decide +kernel)),
    (by rw [← C177.index_eq]; exact equation_clause hs C177.rel false (by decide) (by decide +kernel)),
    (by rw [← C178.index_eq]; exact equation_clause hs C178.rel false (by decide) (by decide +kernel)),
    (by rw [← C179.index_eq]; exact equation_clause hs C179.rel true (by decide) (by decide +kernel)),
    (by rw [← C180.index_eq]; exact equation_clause hs C180.rel true (by decide) (by decide +kernel)),
    (by rw [← C181.index_eq]; exact equation_clause hs C181.rel false (by decide) (by decide +kernel)),
    (by rw [← C182.index_eq]; exact equation_clause hs C182.rel false (by decide) (by decide +kernel)),
    (by rw [← C183.index_eq]; exact equation_clause hs C183.rel false (by decide) (by decide +kernel)),
    (by rw [← C184.index_eq]; exact equation_clause hs C184.rel false (by decide) (by decide +kernel)),
    (by rw [← C185.index_eq]; exact equation_clause hs C185.rel false (by decide) (by decide +kernel)),
    (by rw [← C186.index_eq]; exact equation_clause hs C186.rel false (by decide) (by decide +kernel)),
    (by rw [← C187.index_eq]; exact equation_clause hs C187.rel false (by decide) (by decide +kernel)),
    (by rw [← C188.index_eq]; exact equation_clause hs C188.rel true (by decide) (by decide +kernel)),
    (by rw [← C189.index_eq]; exact equation_clause hs C189.rel true (by decide) (by decide +kernel)),
    (by rw [← C190.index_eq]; exact equation_clause hs C190.rel true (by decide) (by decide +kernel)),
    (by rw [← C191.index_eq]; exact equation_clause hs C191.rel false (by decide) (by decide +kernel)),
    (by rw [← C192.index_eq]; exact equation_clause hs C192.rel true (by decide) (by decide +kernel)),
    (by rw [← C193.index_eq]; exact equation_clause hs C193.rel true (by decide) (by decide +kernel)),
    (by rw [← C194.index_eq]; exact equation_clause hs C194.rel true (by decide) (by decide +kernel)),
    (by rw [← C195.index_eq]; exact equation_clause hs C195.rel false (by decide) (by decide +kernel)),
    (by rw [← C196.index_eq]; exact equation_clause hs C196.rel false (by decide) (by decide +kernel)),
    (by rw [← C197.index_eq]; exact equation_clause hs C197.rel false (by decide) (by decide +kernel)),
    (by rw [← C198.index_eq]; exact equation_clause hs C198.rel false (by decide) (by decide +kernel)),
    (by rw [← C199.index_eq]; exact equation_clause hs C199.rel true (by decide) (by decide +kernel)),
    (by rw [← C200.index_eq]; exact equation_clause hs C200.rel false (by decide) (by decide +kernel)),
    (by rw [← C201.index_eq]; exact equation_clause hs C201.rel true (by decide) (by decide +kernel)),
    (by rw [← C202.index_eq]; exact equation_clause hs C202.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [23, 73, 59], ⟨27, false, (360817/1000000)⟩⟩, ⟨.polynomial 1, [3, 45, 33], ⟨479, false, (88777/250000)⟩⟩, ⟨.polynomial 2, [89, 80, 87, 86, 21], ⟨24, true, (21719/125000)⟩⟩, ⟨.polynomial 3, [90, 77, 88, 86, 22], ⟨25, true, (52577/250000)⟩⟩, ⟨.polynomial 4, [91, 62, 89, 72, 28], ⟨239, true, (110583/1000000)⟩⟩, ⟨.polynomial 5, [92, 56, 88, 73, 25], ⟨235, true, (36873/250000)⟩⟩, ⟨.polynomial 6, [89, 60, 88, 63, 28], ⟨358, true, (99623/1000000)⟩⟩, ⟨.polynomial 7, [91, 48, 85, 61, 15], ⟨48, true, (17849/100000)⟩⟩]
def state0 : List Endpoint := [⟨48, true, (17849/100000)⟩, ⟨358, true, (99623/1000000)⟩, ⟨235, true, (36873/250000)⟩, ⟨239, true, (110583/1000000)⟩, ⟨25, true, (52577/250000)⟩, ⟨24, true, (21719/125000)⟩, ⟨479, false, (88777/250000)⟩, ⟨27, false, (360817/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [91, 54, 82, 65, 26], ⟨359, true, (18437/100000)⟩⟩, ⟨.polynomial 9, [92, 49, 86, 61, 16], ⟨56, true, (200641/1000000)⟩⟩, ⟨.polynomial 10, [93, 49, 86, 63, 26], ⟨357, true, (15179/100000)⟩⟩, ⟨.polynomial 11, [78, 50, 73, 55, 15], ⟨127, true, (129437/1000000)⟩⟩, ⟨.polynomial 12, [91, 71, 85, 77, 10], ⟨27, true, (29227/200000)⟩⟩, ⟨.polynomial 13, [98, 59, 87, 76, 30], ⟨259, true, (159673/1000000)⟩⟩, ⟨.polynomial 14, [92, 73, 87, 77, 12], ⟨29, true, (56593/200000)⟩⟩, ⟨.polynomial 14, [93, 74, 88, 78, 38], ⟨479, true, (2297/12500)⟩⟩]
def state1 : List Endpoint := [⟨479, true, (2297/12500)⟩, ⟨29, true, (56593/200000)⟩, ⟨259, true, (159673/1000000)⟩, ⟨27, true, (29227/200000)⟩, ⟨127, true, (129437/1000000)⟩, ⟨357, true, (15179/100000)⟩, ⟨56, true, (200641/1000000)⟩, ⟨359, true, (18437/100000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [90, 57, 88, 62, 33], ⟨589, true, (130551/1000000)⟩⟩, ⟨.polynomial 16, [64, 104, 69, 14, 72, 13, 27], ⟨26, true, (4729/50000)⟩⟩, ⟨.polynomial 17, [71, 98, 58, 102, 70, 99, 36], ⟨136, true, (14003/62500)⟩⟩, ⟨.polynomial 18, [71, 98, 56, 103, 8, 99, 37], ⟨367, true, (48179/500000)⟩⟩, ⟨.polynomial 19, [72, 98, 56, 104, 11, 100, 38], ⟨369, true, (39171/250000)⟩⟩, ⟨.polynomial 20, [50, 102, 52, 101, 54, 13, 38], ⟨168, true, (15173/125000)⟩⟩, ⟨.polynomial 21, [68, 4, 96, 88, 100, 83, 40], ⟨269, true, (143891/1000000)⟩⟩, ⟨.polynomial 22, [71, 82, 62, 86, 67, 9, 34], ⟨457, true, (139931/1000000)⟩⟩]
def state2 : List Endpoint := [⟨457, true, (139931/1000000)⟩, ⟨269, true, (143891/1000000)⟩, ⟨168, true, (15173/125000)⟩, ⟨369, true, (39171/250000)⟩, ⟨367, true, (48179/500000)⟩, ⟨136, true, (14003/62500)⟩, ⟨26, true, (4729/50000)⟩, ⟨589, true, (130551/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [64, 83, 58, 10, 63, 1, 35], ⟨567, true, (49397/500000)⟩⟩, ⟨.polynomial 24, [12, 16, 84, 108, 98, 19, 48], ⟨357, true, (164651/1000000)⟩⟩, ⟨.polynomial 25, [107, 78, 71, 109, 106, 79, 36], ⟨16, true, (10633/40000)⟩⟩, ⟨.polynomial 26, [107, 1, 70, 110, 106, 79, 37], ⟨67, true, (48303/250000)⟩⟩, ⟨.polynomial 27, [108, 21, 70, 111, 20, 80, 38], ⟨68, true, (160393/1000000)⟩⟩, ⟨.polynomial 28, [95, 3, 72, 23, 94, 81, 39], ⟨267, true, (117197/1000000)⟩⟩, ⟨.polynomial 29, [89, 111, 103, 97, 15, 74, 32], ⟨27, true, (175489/1000000)⟩⟩, ⟨.polynomial 30, [25, 76, 83, 98, 100, 79, 40], ⟨256, true, (24233/250000)⟩⟩]
def state3 : List Endpoint := [⟨256, true, (24233/250000)⟩, ⟨27, true, (175489/1000000)⟩, ⟨267, true, (117197/1000000)⟩, ⟨68, true, (160393/1000000)⟩, ⟨67, true, (48303/250000)⟩, ⟨16, true, (10633/40000)⟩, ⟨357, true, (164651/1000000)⟩, ⟨567, true, (49397/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [67, 99, 91, 80, 18, 76, 34], ⟨257, true, (154299/1000000)⟩⟩, ⟨.polynomial 32, [120, 68, 27, 106, 116, 92, 58], ⟨379, true, (22453/200000)⟩⟩, ⟨.polynomial 33, [3, 107, 93], ⟨29, true, (361489/1000000)⟩⟩, ⟨.polynomial 34, [115, 25, 82], ⟨45, true, (386641/1000000)⟩⟩, ⟨.polynomial 35, [116, 9, 81], ⟨14, true, (18073/40000)⟩⟩, ⟨.polynomial 36, [117, 9, 80], ⟨47, true, (94803/250000)⟩⟩, ⟨.polynomial 37, [10, 111, 68], ⟨69, true, (94803/250000)⟩⟩, ⟨.polynomial 38, [105, 7, 86], ⟨245, true, (70733/250000)⟩⟩]
def state4 : List Endpoint := [⟨245, true, (70733/250000)⟩, ⟨69, true, (94803/250000)⟩, ⟨47, true, (94803/250000)⟩, ⟨14, true, (18073/40000)⟩, ⟨45, true, (386641/1000000)⟩, ⟨29, true, (361489/1000000)⟩, ⟨379, true, (22453/200000)⟩, ⟨257, true, (154299/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨245, true, (70733/250000)⟩, ⟨69, true, (94803/250000)⟩, ⟨47, true, (94803/250000)⟩, ⟨14, true, (18073/40000)⟩, ⟨45, true, (386641/1000000)⟩, ⟨29, true, (361489/1000000)⟩, ⟨379, true, (22453/200000)⟩, ⟨257, true, (154299/1000000)⟩, ⟨256, true, (24233/250000)⟩, ⟨27, true, (175489/1000000)⟩, ⟨267, true, (117197/1000000)⟩, ⟨68, true, (160393/1000000)⟩, ⟨67, true, (48303/250000)⟩, ⟨567, true, (49397/500000)⟩, ⟨457, true, (139931/1000000)⟩, ⟨168, true, (15173/125000)⟩, ⟨369, true, (39171/250000)⟩, ⟨367, true, (48179/500000)⟩, ⟨136, true, (14003/62500)⟩, ⟨589, true, (130551/1000000)⟩, ⟨479, true, (2297/12500)⟩, ⟨127, true, (129437/1000000)⟩, ⟨56, true, (200641/1000000)⟩, ⟨359, true, (18437/100000)⟩, ⟨358, true, (99623/1000000)⟩, ⟨235, true, (36873/250000)⟩, ⟨239, true, (110583/1000000)⟩, ⟨24, true, (21719/125000)⟩, ⟨27, false, (360817/1000000)⟩, ⟨158, false, (825212458953/1000000000000)⟩, ⟨489, false, (166129968361/250000000000)⟩, ⟨149, false, (27055378927/50000000000)⟩, ⟨458, false, (47347074973/125000000000)⟩, ⟨145, false, (113057984499/200000000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (46909/100000)⟩, ⟨345, false, (46909/100000)⟩, ⟨129, false, (54839494713/100000000000)⟩, ⟨249, false, (875981/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (218733/250000)⟩, ⟨59, false, (1270619997/1953125000)⟩, ⟨49, false, (418888077819/500000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (206923610987/250000000000)⟩, ⟨38, false, (393401350097/1000000000000)⟩, ⟨35, false, (867571/1000000)⟩, ⟨34, false, (47254015443/62500000000)⟩, ⟨29, false, (273408197/500000000)⟩, ⟨28, false, (354782865959/1000000000000)⟩, ⟨25, false, (798780791/1250000000)⟩, ⟨24, false, (36439862421/62500000000)⟩, ⟨23, false, (4199907/19531250)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (53091/100000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (86942015501/200000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (91819364747/200000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨58, true, (378259672427/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (53091/100000)⟩, ⟨34, true, (14206378709/50000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 18, 19, 20, 21, 23, 24, 28, 30, 31, 33, 34, 35, 37, 39, 40, 41, 42, 43, 44, 45, 46, 50, 51, 52, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 72, 74, 75, 78, 79, 82, 83, 84, 85, 86, 87, 89, 90, 92, 93, 94, 95, 96, 97, 99, 100, 104, 106, 107, 108, 110, 111, 113, 114, 115, 116, 117, 118, 120, 122, 123, 124, 126, 127] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [77, 10, 61], ⟨247, true, (303197/1000000)⟩⟩, ⟨.polynomial 40, [8, 22, 60], ⟨125, true, (11773/31250)⟩⟩, ⟨.polynomial 41, [73, 19, 63], ⟨347, true, (141179/500000)⟩⟩, ⟨.polynomial 42, [17, 65, 62], ⟨145, true, (325931/1000000)⟩⟩, ⟨.polynomial 43, [67, 64, 19], ⟨148, true, (38423/125000)⟩⟩, ⟨.polynomial 44, [67, 25, 60], ⟨149, true, (2311/6250)⟩⟩, ⟨.polynomial 45, [65, 19, 62], ⟨156, true, (142397/500000)⟩⟩, ⟨.polynomial 46, [39], ⟨158, true, (365223/1000000)⟩⟩]
def state5 : List Endpoint := [⟨158, true, (365223/1000000)⟩, ⟨156, true, (142397/500000)⟩, ⟨149, true, (2311/6250)⟩, ⟨148, true, (38423/125000)⟩, ⟨145, true, (325931/1000000)⟩, ⟨347, true, (141179/500000)⟩, ⟨125, true, (11773/31250)⟩, ⟨247, true, (303197/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 47, [9, 56], ⟨269, true, (88257/500000)⟩⟩, ⟨.polynomial 48, [9, 41], ⟨258, true, (178173/1000000)⟩⟩, ⟨.polynomial 49, [96], ⟨13, true, (279/1000)⟩⟩, ⟨.polynomial 50, [7], ⟨134, false, (674069/1000000)⟩⟩, ⟨.polynomial 51, [85], ⟨135, false, (721/1000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 0,4, true⟩, [61, 87, 95, 22, 40, 55], ⟨47, false, (65407/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 0,8, true⟩, [62, 88, 96, 23, 106, 54], ⟨78, false, (561507/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,5, false⟩, [63, 89, 97, 24, 105, 40, 38], ⟨357, true, (224537/1000000)⟩⟩]
def state6 : List Endpoint := [⟨357, true, (224537/1000000)⟩, ⟨78, false, (561507/1000000)⟩, ⟨47, false, (65407/125000)⟩, ⟨135, false, (721/1000)⟩, ⟨134, false, (674069/1000000)⟩, ⟨13, true, (279/1000)⟩, ⟨258, true, (178173/1000000)⟩, ⟨269, true, (88257/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 3,1, false⟩, [64, 90, 98, 25, 5, 96, 50], ⟨137, false, (98007/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [65, 91, 99, 26, 21, 17, 81], ⟨457, true, (175243/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,8, true⟩, [66, 92, 100, 27, 102, 8, 37], ⟨578, true, (180779/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 6,8, true⟩, [67, 93, 101, 28, 30, 94, 73], ⟨678, true, (104461/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [63, 85, 42, 108, 113, 101, 45], ⟨236, true, (12543/125000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,8, false⟩, [64, 86, 43, 109, 113, 97, 11], ⟨268, true, (104479/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,8, false⟩, [65, 87, 44, 110, 111, 92, 46], ⟨368, true, (23473/250000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 0,5, false⟩, [9, 84, 35, 111, 66, 108], ⟨56, false, (428199/1000000)⟩⟩]
def state7 : List Endpoint := [⟨56, false, (428199/1000000)⟩, ⟨368, true, (23473/250000)⟩, ⟨268, true, (104479/1000000)⟩, ⟨236, true, (12543/125000)⟩, ⟨678, true, (104461/1000000)⟩, ⟨578, true, (180779/1000000)⟩, ⟨457, true, (175243/1000000)⟩, ⟨137, false, (98007/250000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,4,7), 6, 0,7, false⟩, [10, 85, 36, 112, 10], ⟨67, false, (42157/125000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 3,4, false⟩, [11, 86, 37, 113, 116, 22], ⟨346, true, (100683/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 3,1, false⟩, [12, 87, 38, 114, 15, 14, 9], ⟨136, false, (454549/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 4,5, false⟩, [13, 88, 39, 115, 31, 9], ⟨456, true, (19973/200000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 4,9, false⟩, [14, 89, 40, 116, 115, 48], ⟨469, true, (156007/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 5,9, false⟩, [15, 90, 41, 117, 112, 93, 86], ⟨569, true, (63029/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 0,9, false⟩, [72, 1, 31, 118, 72], ⟨69, false, (58877/100000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 0,2, false⟩, [73, 51, 113, 33, 58, 36], ⟨27, true, (2858/15625)⟩⟩]
def state8 : List Endpoint := [⟨27, true, (2858/15625)⟩, ⟨69, false, (58877/100000)⟩, ⟨569, true, (63029/500000)⟩, ⟨469, true, (156007/1000000)⟩, ⟨456, true, (19973/200000)⟩, ⟨136, false, (454549/1000000)⟩, ⟨346, true, (100683/1000000)⟩, ⟨67, false, (42157/125000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 2,3, false⟩, [73, 89, 114, 117, 125, 57, 58], ⟨237, true, (103303/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [70, 88, 107, 54, 12, 51, 49], ⟨367, true, (6731/50000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,6, true⟩, [71, 89, 108, 55, 42, 27, 4], ⟨567, true, (27133/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [71, 7, 103, 9, 24, 38, 121], ⟨16, true, (313263/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [72, 8, 104, 10, 3, 35, 43], ⟨267, true, (76939/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 7,9, true⟩, [73, 9, 105, 11, 43, 57, 94], ⟨679, true, (23019/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [71, 97, 100, 20, 129, 128, 27], ⟨37, true, (321287/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [72, 98, 101, 21, 42, 125], ⟨17, true, (120233/1000000)⟩⟩]
def state9 : List Endpoint := [⟨17, true, (120233/1000000)⟩, ⟨37, true, (321287/1000000)⟩, ⟨679, true, (23019/200000)⟩, ⟨267, true, (76939/500000)⟩, ⟨16, true, (313263/1000000)⟩, ⟨567, true, (27133/200000)⟩, ⟨367, true, (6731/50000)⟩, ⟨237, true, (103303/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨17, true, (120233/1000000)⟩, ⟨37, true, (321287/1000000)⟩, ⟨679, true, (23019/200000)⟩, ⟨267, true, (76939/500000)⟩, ⟨16, true, (313263/1000000)⟩, ⟨567, true, (27133/200000)⟩, ⟨367, true, (6731/50000)⟩, ⟨27, true, (2858/15625)⟩, ⟨69, false, (58877/100000)⟩, ⟨569, true, (63029/500000)⟩, ⟨469, true, (156007/1000000)⟩, ⟨136, false, (454549/1000000)⟩, ⟨346, true, (100683/1000000)⟩, ⟨67, false, (42157/125000)⟩, ⟨56, false, (428199/1000000)⟩, ⟨368, true, (23473/250000)⟩, ⟨268, true, (104479/1000000)⟩, ⟨236, true, (12543/125000)⟩, ⟨678, true, (104461/1000000)⟩, ⟨578, true, (180779/1000000)⟩, ⟨457, true, (175243/1000000)⟩, ⟨357, true, (224537/1000000)⟩, ⟨78, false, (561507/1000000)⟩, ⟨47, false, (65407/125000)⟩, ⟨135, false, (721/1000)⟩, ⟨134, false, (674069/1000000)⟩, ⟨13, true, (279/1000)⟩, ⟨269, true, (88257/500000)⟩, ⟨158, true, (365223/1000000)⟩, ⟨149, true, (2311/6250)⟩, ⟨148, true, (38423/125000)⟩, ⟨125, true, (11773/31250)⟩, ⟨47, true, (94803/250000)⟩, ⟨379, true, (22453/200000)⟩, ⟨257, true, (154299/1000000)⟩, ⟨67, true, (48303/250000)⟩, ⟨369, true, (39171/250000)⟩, ⟨358, true, (99623/1000000)⟩, ⟨235, true, (36873/250000)⟩, ⟨27, false, (360817/1000000)⟩, ⟨158, false, (825212458953/1000000000000)⟩, ⟨489, false, (166129968361/250000000000)⟩, ⟨149, false, (27055378927/50000000000)⟩, ⟨145, false, (113057984499/200000000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (46909/100000)⟩, ⟨345, false, (46909/100000)⟩, ⟨129, false, (54839494713/100000000000)⟩, ⟨249, false, (875981/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (218733/250000)⟩, ⟨49, false, (418888077819/500000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (206923610987/250000000000)⟩, ⟨38, false, (393401350097/1000000000000)⟩, ⟨35, false, (867571/1000000)⟩, ⟨34, false, (47254015443/62500000000)⟩, ⟨29, false, (273408197/500000000)⟩, ⟨28, false, (354782865959/1000000000000)⟩, ⟨25, false, (798780791/1250000000)⟩, ⟨24, false, (36439862421/62500000000)⟩, ⟨23, false, (4199907/19531250)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (53091/100000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (86942015501/200000000000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (91819364747/200000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (53091/100000)⟩, ⟨34, true, (14206378709/50000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 31, 32, 34, 35, 38, 42, 46, 47, 52, 56, 64, 65, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 112, 114, 117, 118, 119, 121, 122, 123, 125, 127, 128, 129, 130, 131, 132, 133] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [43, 68, 71, 20, 82, 31], ⟨127, true, (137509/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [44, 69, 72, 21, 47, 26], ⟨347, false, (529451/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 4,9, true⟩, [45, 70, 73, 22, 75, 44], ⟨479, false, (69553/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 1,8, false⟩, [46, 71, 74, 23, 33, 31], ⟨178, true, (22131/200000)⟩⟩, ⟨.polynomial 52, [5, 58], ⟨78, true, (5059/20000)⟩⟩, ⟨.polynomial 0, [12, 90, 85], ⟨29, true, (23057/62500)⟩⟩, ⟨.polynomial 53, [7, 91, 39], ⟨39, true, (65819/125000)⟩⟩, ⟨.polynomial 54, [96, 11, 79], ⟨14, true, (499263/1000000)⟩⟩]
def state10 : List Endpoint := [⟨14, true, (499263/1000000)⟩, ⟨39, true, (65819/125000)⟩, ⟨29, true, (23057/62500)⟩, ⟨78, true, (5059/20000)⟩, ⟨178, true, (22131/200000)⟩, ⟨479, false, (69553/200000)⟩, ⟨347, false, (529451/1000000)⟩, ⟨127, true, (137509/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 55, [95, 8, 76], ⟨15, true, (306233/1000000)⟩⟩, ⟨.polynomial 56, [44, 94, 11], ⟨69, true, (401307/1000000)⟩⟩, ⟨.polynomial 57, [5, 95, 72], ⟨89, true, (8779/20000)⟩⟩, ⟨.polynomial 58, [92, 14, 81], ⟨247, true, (169939/500000)⟩⟩, ⟨.polynomial 59, [93, 39, 22], ⟨249, true, (425521/1000000)⟩⟩, ⟨.polynomial 60, [47, 12, 81], ⟨125, true, (48101/125000)⟩⟩, ⟨.polynomial 61, [26, 20, 84], ⟨347, true, (328303/1000000)⟩⟩, ⟨.polynomial 62, [27, 51, 25], ⟨349, true, (206687/500000)⟩⟩]
def state11 : List Endpoint := [⟨349, true, (206687/500000)⟩, ⟨347, true, (328303/1000000)⟩, ⟨125, true, (48101/125000)⟩, ⟨249, true, (425521/1000000)⟩, ⟨247, true, (169939/500000)⟩, ⟨89, true, (8779/20000)⟩, ⟨69, true, (401307/1000000)⟩, ⟨15, true, (306233/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 63, [36, 87, 84], ⟨145, true, (361243/1000000)⟩⟩, ⟨.polynomial 64, [87, 86, 35], ⟨478, true, (290461/1000000)⟩⟩, ⟨.polynomial 65, [87, 28, 81], ⟨489, true, (342007/1000000)⟩⟩, ⟨.polynomial 66, [87, 24, 84], ⟨156, true, (64333/200000)⟩⟩, ⟨.polynomial 67, [85, 84, 22], ⟨169, true, (60219/200000)⟩⟩, ⟨.polynomial 68, [17, 85, 83], ⟨189, true, (59331/200000)⟩⟩, ⟨.polynomial 2, [116, 110, 16, 114, 75], ⟨24, true, (25577/125000)⟩⟩, ⟨.polynomial 3, [117, 109, 17, 114, 76], ⟨25, true, (13399/50000)⟩⟩]
def state12 : List Endpoint := [⟨25, true, (13399/50000)⟩, ⟨24, true, (25577/125000)⟩, ⟨189, true, (59331/200000)⟩, ⟨169, true, (60219/200000)⟩, ⟨156, true, (64333/200000)⟩, ⟨489, true, (342007/1000000)⟩, ⟨478, true, (290461/1000000)⟩, ⟨145, true, (361243/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 69, [116, 14, 17, 113, 75], ⟨36, true, (24319/125000)⟩⟩, ⟨.polynomial 70, [119, 102, 51, 63, 80], ⟨123, true, (52171/500000)⟩⟩, ⟨.polynomial 5, [120, 63, 117, 109, 80], ⟨235, true, (149057/1000000)⟩⟩, ⟨.polynomial 71, [121, 101, 20, 110, 81], ⟨239, true, (146461/1000000)⟩⟩, ⟨.polynomial 72, [118, 12, 21, 106, 84], ⟨389, true, (23123/200000)⟩⟩, ⟨.polynomial 73, [106, 44, 105, 104, 40], ⟨358, true, (32173/250000)⟩⟩, ⟨.polynomial 74, [7, 100, 119, 18, 53], ⟨246, true, (48387/500000)⟩⟩, ⟨.polynomial 75, [123, 101, 120, 16, 54], ⟨346, true, (108849/1000000)⟩⟩]
def state13 : List Endpoint := [⟨346, true, (108849/1000000)⟩, ⟨246, true, (48387/500000)⟩, ⟨358, true, (32173/250000)⟩, ⟨389, true, (23123/200000)⟩, ⟨239, true, (146461/1000000)⟩, ⟨235, true, (149057/1000000)⟩, ⟨123, true, (52171/500000)⟩, ⟨36, true, (24319/125000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 76, [124, 14, 64, 110, 30], ⟨48, true, (55621/250000)⟩⟩, ⟨.polynomial 77, [117, 15, 21, 111, 31], ⟨248, true, (110721/1000000)⟩⟩, ⟨.polynomial 9, [125, 14, 25, 110, 58], ⟨56, true, (138179/500000)⟩⟩, ⟨.polynomial 78, [126, 44, 121, 111, 49], ⟨359, true, (21689/100000)⟩⟩, ⟨.polynomial 79, [28, 104, 27, 107, 79], ⟨17, true, (66259/500000)⟩⟩, ⟨.polynomial 11, [119, 105, 23, 108, 80], ⟨127, true, (34709/250000)⟩⟩, ⟨.polynomial 80, [127, 43, 3, 108, 51], ⟨456, true, (113617/1000000)⟩⟩, ⟨.polynomial 12, [71, 119, 124, 27, 36], ⟨27, true, (1923/10000)⟩⟩]
def state14 : List Endpoint := [⟨27, true, (1923/10000)⟩, ⟨456, true, (113617/1000000)⟩, ⟨127, true, (34709/250000)⟩, ⟨17, true, (66259/500000)⟩, ⟨359, true, (21689/100000)⟩, ⟨56, true, (138179/500000)⟩, ⟨248, true, (110721/1000000)⟩, ⟨48, true, (55621/250000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨27, true, (1923/10000)⟩, ⟨456, true, (113617/1000000)⟩, ⟨127, true, (34709/250000)⟩, ⟨17, true, (66259/500000)⟩, ⟨359, true, (21689/100000)⟩, ⟨56, true, (138179/500000)⟩, ⟨248, true, (110721/1000000)⟩, ⟨48, true, (55621/250000)⟩, ⟨346, true, (108849/1000000)⟩, ⟨246, true, (48387/500000)⟩, ⟨358, true, (32173/250000)⟩, ⟨389, true, (23123/200000)⟩, ⟨239, true, (146461/1000000)⟩, ⟨235, true, (149057/1000000)⟩, ⟨123, true, (52171/500000)⟩, ⟨36, true, (24319/125000)⟩, ⟨25, true, (13399/50000)⟩, ⟨24, true, (25577/125000)⟩, ⟨189, true, (59331/200000)⟩, ⟨169, true, (60219/200000)⟩, ⟨156, true, (64333/200000)⟩, ⟨489, true, (342007/1000000)⟩, ⟨478, true, (290461/1000000)⟩, ⟨145, true, (361243/1000000)⟩, ⟨349, true, (206687/500000)⟩, ⟨249, true, (425521/1000000)⟩, ⟨247, true, (169939/500000)⟩, ⟨89, true, (8779/20000)⟩, ⟨14, true, (499263/1000000)⟩, ⟨39, true, (65819/125000)⟩, ⟨29, true, (23057/62500)⟩, ⟨78, true, (5059/20000)⟩, ⟨347, false, (529451/1000000)⟩, ⟨37, true, (321287/1000000)⟩, ⟨267, true, (76939/500000)⟩, ⟨567, true, (27133/200000)⟩, ⟨69, false, (58877/100000)⟩, ⟨569, true, (63029/500000)⟩, ⟨469, true, (156007/1000000)⟩, ⟨136, false, (454549/1000000)⟩, ⟨56, false, (428199/1000000)⟩, ⟨268, true, (104479/1000000)⟩, ⟨236, true, (12543/125000)⟩, ⟨578, true, (180779/1000000)⟩, ⟨457, true, (175243/1000000)⟩, ⟨357, true, (224537/1000000)⟩, ⟨78, false, (561507/1000000)⟩, ⟨134, false, (674069/1000000)⟩, ⟨13, true, (279/1000)⟩, ⟨149, true, (2311/6250)⟩, ⟨47, true, (94803/250000)⟩, ⟨27, false, (360817/1000000)⟩, ⟨158, false, (825212458953/1000000000000)⟩, ⟨489, false, (166129968361/250000000000)⟩, ⟨149, false, (27055378927/50000000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (46909/100000)⟩, ⟨345, false, (46909/100000)⟩, ⟨129, false, (54839494713/100000000000)⟩, ⟨249, false, (875981/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (218733/250000)⟩, ⟨49, false, (418888077819/500000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (206923610987/250000000000)⟩, ⟨38, false, (393401350097/1000000000000)⟩, ⟨29, false, (273408197/500000000)⟩, ⟨28, false, (354782865959/1000000000000)⟩, ⟨25, false, (798780791/1250000000)⟩, ⟨24, false, (36439862421/62500000000)⟩, ⟨23, false, (4199907/19531250)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (53091/100000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (86942015501/200000000000)⟩, ⟨279, true, (93/1000)⟩, ⟨124, true, (91819364747/200000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (53091/100000)⟩, ⟨34, true, (14206378709/50000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 27, 28, 29, 32, 33, 34, 35, 38, 41, 43, 45, 48, 49, 50, 51, 54, 56, 57, 59, 60, 61, 62, 65, 66, 69, 72, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 116, 117, 118, 119, 120, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.polynomial 81, [29, 86, 90, 12, 66], ⟨379, true, (57231/500000)⟩⟩, ⟨.polynomial 13, [31, 82, 92, 26, 63], ⟨259, true, (182661/1000000)⟩⟩, ⟨.polynomial 14, [95, 88, 92, 27, 68], ⟨479, true, (95201/500000)⟩⟩, ⟨.polynomial 17, [42, 66, 86, 97, 85, 31, 23], ⟨34, false, (169301/250000)⟩⟩, ⟨.polynomial 17, [87, 98, 24, 101, 86, 32, 67], ⟨136, true, (33913/125000)⟩⟩, ⟨.polynomial 17, [88, 99, 25, 102, 87, 33, 44], ⟨45, true, (102959/250000)⟩⟩, ⟨.polynomial 18, [88, 56, 41, 103, 51, 100, 69], ⟨367, true, (68619/500000)⟩⟩, ⟨.polynomial 19, [89, 100, 44, 104, 11, 101, 70], ⟨369, true, (4367/25000)⟩⟩]
def state15 : List Endpoint := [⟨369, true, (4367/25000)⟩, ⟨367, true, (68619/500000)⟩, ⟨45, true, (102959/250000)⟩, ⟨136, true, (33913/125000)⟩, ⟨34, false, (169301/250000)⟩, ⟨479, true, (95201/500000)⟩, ⟨259, true, (182661/1000000)⟩, ⟨379, true, (57231/500000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 20, [79, 36, 26, 102, 27, 15, 70], ⟨168, true, (168313/1000000)⟩⟩, ⟨.polynomial 82, [3, 95, 90, 9, 100, 35, 71], ⟨257, true, (180251/1000000)⟩⟩, ⟨.polynomial 83, [95, 108, 38, 98, 58, 16, 6], ⟨128, true, (173877/1000000)⟩⟩, ⟨.polynomial 84, [35, 109, 104, 99, 40, 17, 7], ⟨289, true, (59541/250000)⟩⟩, ⟨.polynomial 85, [95, 53, 32, 100, 94, 1, 51], ⟨258, true, (223417/1000000)⟩⟩, ⟨.polynomial 26, [107, 58, 91, 109, 63, 95, 70], ⟨67, true, (224953/1000000)⟩⟩, ⟨.polynomial 29, [100, 42, 104, 101, 44, 93, 68], ⟨27, true, (228117/1000000)⟩⟩, ⟨.polynomial 30, [28, 95, 97, 102, 57, 38, 62], ⟨256, true, (137681/1000000)⟩⟩]
def state16 : List Endpoint := [⟨256, true, (137681/1000000)⟩, ⟨27, true, (228117/1000000)⟩, ⟨67, true, (224953/1000000)⟩, ⟨258, true, (223417/1000000)⟩, ⟨289, true, (59541/250000)⟩, ⟨128, true, (173877/1000000)⟩, ⟨257, true, (180251/1000000)⟩, ⟨168, true, (168313/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 86, [58, 65, 8, 103, 28, 96, 63], ⟨269, true, (97111/500000)⟩⟩, ⟨.polynomial 87, [113, 39, 27, 67, 112, 61, 49], ⟨58, true, (414217/1000000)⟩⟩, ⟨.polynomial 88, [65, 58, 46, 100, 66, 19, 38], ⟨34, false, (81803/125000)⟩⟩, ⟨.polynomial 89, [115, 92, 101, 22, 34, 95, 59], ⟨137, true, (186343/1000000)⟩⟩, ⟨.polynomial 90, [27, 92, 41, 23, 47, 99, 82], ⟨178, true, (63761/500000)⟩⟩, ⟨.polynomial 91, [8, 111, 3, 107, 119, 95, 89], ⟨789, true, (26583/250000)⟩⟩, ⟨.polynomial 33, [7, 88, 108], ⟨79, false, (2257/10000)⟩⟩, ⟨.polynomial 33, [8, 113, 109], ⟨29, true, (414117/1000000)⟩⟩]
def state17 : List Endpoint := [⟨29, true, (414117/1000000)⟩, ⟨79, false, (2257/10000)⟩, ⟨789, true, (26583/250000)⟩, ⟨178, true, (63761/500000)⟩, ⟨137, true, (186343/1000000)⟩, ⟨34, false, (81803/125000)⟩, ⟨58, true, (414217/1000000)⟩, ⟨269, true, (97111/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨29, true, (414117/1000000)⟩, ⟨79, false, (2257/10000)⟩, ⟨789, true, (26583/250000)⟩, ⟨178, true, (63761/500000)⟩, ⟨137, true, (186343/1000000)⟩, ⟨34, false, (81803/125000)⟩, ⟨269, true, (97111/500000)⟩, ⟨256, true, (137681/1000000)⟩, ⟨27, true, (228117/1000000)⟩, ⟨67, true, (224953/1000000)⟩, ⟨258, true, (223417/1000000)⟩, ⟨289, true, (59541/250000)⟩, ⟨257, true, (180251/1000000)⟩, ⟨168, true, (168313/1000000)⟩, ⟨369, true, (4367/25000)⟩, ⟨367, true, (68619/500000)⟩, ⟨136, true, (33913/125000)⟩, ⟨479, true, (95201/500000)⟩, ⟨259, true, (182661/1000000)⟩, ⟨379, true, (57231/500000)⟩, ⟨456, true, (113617/1000000)⟩, ⟨127, true, (34709/250000)⟩, ⟨17, true, (66259/500000)⟩, ⟨359, true, (21689/100000)⟩, ⟨56, true, (138179/500000)⟩, ⟨248, true, (110721/1000000)⟩, ⟨346, true, (108849/1000000)⟩, ⟨246, true, (48387/500000)⟩, ⟨358, true, (32173/250000)⟩, ⟨389, true, (23123/200000)⟩, ⟨239, true, (146461/1000000)⟩, ⟨235, true, (149057/1000000)⟩, ⟨123, true, (52171/500000)⟩, ⟨25, true, (13399/50000)⟩, ⟨24, true, (25577/125000)⟩, ⟨156, true, (64333/200000)⟩, ⟨145, true, (361243/1000000)⟩, ⟨14, true, (499263/1000000)⟩, ⟨78, true, (5059/20000)⟩, ⟨37, true, (321287/1000000)⟩, ⟨267, true, (76939/500000)⟩, ⟨69, false, (58877/100000)⟩, ⟨469, true, (156007/1000000)⟩, ⟨236, true, (12543/125000)⟩, ⟨578, true, (180779/1000000)⟩, ⟨78, false, (561507/1000000)⟩, ⟨27, false, (360817/1000000)⟩, ⟨158, false, (825212458953/1000000000000)⟩, ⟨489, false, (166129968361/250000000000)⟩, ⟨149, false, (27055378927/50000000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (46909/100000)⟩, ⟨345, false, (46909/100000)⟩, ⟨129, false, (54839494713/100000000000)⟩, ⟨249, false, (875981/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (218733/250000)⟩, ⟨49, false, (418888077819/500000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (206923610987/250000000000)⟩, ⟨38, false, (393401350097/1000000000000)⟩, ⟨29, false, (273408197/500000000)⟩, ⟨28, false, (354782865959/1000000000000)⟩, ⟨25, false, (798780791/1250000000)⟩, ⟨24, false, (36439862421/62500000000)⟩, ⟨23, false, (4199907/19531250)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (53091/100000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨124, true, (91819364747/200000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (53091/100000)⟩, ⟨34, true, (14206378709/50000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 32, 33, 34, 35, 36, 37, 38, 40, 41, 44, 47, 52, 55, 57, 58, 60, 62, 66, 67, 70, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113, 114, 115, 116, 118, 119, 120, 121, 123] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 92, [39, 84, 19], ⟨39, true, (528749/1000000)⟩⟩, ⟨.polynomial 34, [88, 25, 21], ⟨45, true, (19319/40000)⟩⟩, ⟨.polynomial 36, [89, 11, 75], ⟨47, true, (410953/1000000)⟩⟩, ⟨.polynomial 93, [0, 87, 20], ⟨49, true, (138871/200000)⟩⟩, ⟨.polynomial 94, [90, 26, 75], ⟨15, true, (159259/500000)⟩⟩, ⟨.polynomial 95, [43, 89, 7], ⟨89, true, (226141/500000)⟩⟩, ⟨.polynomial 38, [33, 13, 26], ⟨245, true, (43509/125000)⟩⟩, ⟨.polynomial 39, [34, 47, 80], ⟨247, true, (85913/250000)⟩⟩]
def state18 : List Endpoint := [⟨247, true, (85913/250000)⟩, ⟨245, true, (43509/125000)⟩, ⟨89, true, (226141/500000)⟩, ⟨15, true, (159259/500000)⟩, ⟨49, true, (138871/200000)⟩, ⟨47, true, (410953/1000000)⟩, ⟨45, true, (19319/40000)⟩, ⟨39, true, (528749/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 96, [35, 14, 50], ⟨249, true, (447003/1000000)⟩⟩, ⟨.polynomial 40, [21, 30, 80], ⟨125, true, (412087/1000000)⟩⟩, ⟨.polynomial 97, [36, 87, 30], ⟨345, true, (157733/500000)⟩⟩, ⟨.polynomial 98, [37, 27, 86], ⟨134, true, (473153/1000000)⟩⟩, ⟨.polynomial 41, [38, 27, 85], ⟨347, true, (339087/1000000)⟩⟩, ⟨.polynomial 43, [88, 85, 26], ⟨148, true, (354313/1000000)⟩⟩, ⟨.polynomial 99, [85, 58, 17], ⟨158, true, (401301/1000000)⟩⟩, ⟨.polynomial 100, [15, 56], ⟨26, true, (175779/1000000)⟩⟩]
def state19 : List Endpoint := [⟨26, true, (175779/1000000)⟩, ⟨158, true, (401301/1000000)⟩, ⟨148, true, (354313/1000000)⟩, ⟨347, true, (339087/1000000)⟩, ⟨134, true, (473153/1000000)⟩, ⟨345, true, (157733/500000)⟩, ⟨125, true, (412087/1000000)⟩, ⟨249, true, (447003/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 101, [24, 61], ⟨28, true, (102907/1000000)⟩⟩, ⟨.polynomial 102, [16, 58], ⟨36, true, (56109/250000)⟩⟩, ⟨.polynomial 49, [13], ⟨13, true, (159259/500000)⟩⟩, ⟨.polynomial 50, [55], ⟨134, false, (638757/1000000)⟩⟩, ⟨.polynomial 50, [8], ⟨145, false, (526847/1000000)⟩⟩, ⟨.polynomial 51, [10], ⟨135, false, (342267/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 0,4, true⟩, [83, 102, 106, 30, 56, 79], ⟨47, false, (259003/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 0,8, true⟩, [84, 103, 107, 31, 6, 79], ⟨78, false, (279911/500000)⟩⟩]
def state20 : List Endpoint := [⟨78, false, (279911/500000)⟩, ⟨47, false, (259003/500000)⟩, ⟨135, false, (342267/500000)⟩, ⟨145, false, (526847/1000000)⟩, ⟨134, false, (638757/1000000)⟩, ⟨13, true, (159259/500000)⟩, ⟨36, true, (56109/250000)⟩, ⟨28, true, (102907/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 3,5, false⟩, [85, 104, 108, 32, 113, 55, 47], ⟨357, true, (121149/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,1, false⟩, [86, 105, 109, 33, 6, 57, 75], ⟨137, false, (191689/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,6, false⟩, [87, 106, 110, 34, 8, 69, 40], ⟨367, true, (152459/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,9, false⟩, [88, 107, 111, 35, 26, 57], ⟨379, true, (28709/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [89, 108, 112, 36, 26, 21, 104], ⟨457, true, (101353/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,9, false⟩, [90, 109, 113, 37, 25, 20], ⟨479, true, (48529/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 8,9, false⟩, [91, 110, 114, 38, 24, 41], ⟨789, true, (117427/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [89, 51, 55, 118, 122, 114, 62], ⟨236, true, (20111/200000)⟩⟩]
def state21 : List Endpoint := [⟨236, true, (20111/200000)⟩, ⟨789, true, (117427/1000000)⟩, ⟨479, true, (48529/250000)⟩, ⟨457, true, (101353/500000)⟩, ⟨379, true, (28709/250000)⟩, ⟨367, true, (152459/1000000)⟩, ⟨137, false, (191689/500000)⟩, ⟨357, true, (121149/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 2,8, false⟩, [90, 52, 56, 119, 15, 57, 42], ⟨268, true, (122279/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 0,2, true⟩, [10, 106, 42, 120, 97, 79], ⟨26, false, (438467/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 0,5, false⟩, [11, 107, 43, 121, 92, 120], ⟨56, false, (212773/500000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 0,7, false⟩, [12, 108, 44, 122, 12], ⟨67, false, (166003/500000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 0,9, false⟩, [13, 109, 45, 123, 93, 37], ⟨69, false, (288739/500000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 2,4, false⟩, [14, 110, 46, 124, 71, 29], ⟨246, true, (98433/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 2,5, false⟩, [15, 111, 47, 125, 71, 93, 50], ⟨256, false, (36177/100000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 3,4, false⟩, [16, 112, 48, 126, 129, 26], ⟨346, true, (6993/62500)⟩⟩]
def state22 : List Endpoint := [⟨346, true, (6993/62500)⟩, ⟨256, false, (36177/100000)⟩, ⟨246, true, (98433/1000000)⟩, ⟨69, false, (288739/500000)⟩, ⟨67, false, (166003/500000)⟩, ⟨56, false, (212773/500000)⟩, ⟨26, false, (438467/1000000)⟩, ⟨268, true, (122279/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨346, true, (6993/62500)⟩, ⟨256, false, (36177/100000)⟩, ⟨246, true, (98433/1000000)⟩, ⟨69, false, (288739/500000)⟩, ⟨67, false, (166003/500000)⟩, ⟨56, false, (212773/500000)⟩, ⟨26, false, (438467/1000000)⟩, ⟨268, true, (122279/1000000)⟩, ⟨236, true, (20111/200000)⟩, ⟨789, true, (117427/1000000)⟩, ⟨479, true, (48529/250000)⟩, ⟨457, true, (101353/500000)⟩, ⟨379, true, (28709/250000)⟩, ⟨367, true, (152459/1000000)⟩, ⟨137, false, (191689/500000)⟩, ⟨357, true, (121149/500000)⟩, ⟨78, false, (279911/500000)⟩, ⟨47, false, (259003/500000)⟩, ⟨135, false, (342267/500000)⟩, ⟨145, false, (526847/1000000)⟩, ⟨134, false, (638757/1000000)⟩, ⟨13, true, (159259/500000)⟩, ⟨36, true, (56109/250000)⟩, ⟨28, true, (102907/1000000)⟩, ⟨26, true, (175779/1000000)⟩, ⟨158, true, (401301/1000000)⟩, ⟨148, true, (354313/1000000)⟩, ⟨125, true, (412087/1000000)⟩, ⟨249, true, (447003/1000000)⟩, ⟨247, true, (85913/250000)⟩, ⟨15, true, (159259/500000)⟩, ⟨49, true, (138871/200000)⟩, ⟨47, true, (410953/1000000)⟩, ⟨45, true, (19319/40000)⟩, ⟨29, true, (414117/1000000)⟩, ⟨137, true, (186343/1000000)⟩, ⟨34, false, (81803/125000)⟩, ⟨256, true, (137681/1000000)⟩, ⟨27, true, (228117/1000000)⟩, ⟨67, true, (224953/1000000)⟩, ⟨289, true, (59541/250000)⟩, ⟨257, true, (180251/1000000)⟩, ⟨168, true, (168313/1000000)⟩, ⟨369, true, (4367/25000)⟩, ⟨136, true, (33913/125000)⟩, ⟨259, true, (182661/1000000)⟩, ⟨127, true, (34709/250000)⟩, ⟨56, true, (138179/500000)⟩, ⟨358, true, (32173/250000)⟩, ⟨389, true, (23123/200000)⟩, ⟨239, true, (146461/1000000)⟩, ⟨156, true, (64333/200000)⟩, ⟨14, true, (499263/1000000)⟩, ⟨27, false, (360817/1000000)⟩, ⟨158, false, (825212458953/1000000000000)⟩, ⟨489, false, (166129968361/250000000000)⟩, ⟨149, false, (27055378927/50000000000)⟩, ⟨358, false, (46909/100000)⟩, ⟨345, false, (46909/100000)⟩, ⟨129, false, (54839494713/100000000000)⟩, ⟨249, false, (875981/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (218733/250000)⟩, ⟨49, false, (418888077819/500000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (206923610987/250000000000)⟩, ⟨38, false, (393401350097/1000000000000)⟩, ⟨29, false, (273408197/500000000)⟩, ⟨28, false, (354782865959/1000000000000)⟩, ⟨25, false, (798780791/1250000000)⟩, ⟨23, false, (4199907/19531250)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (53091/100000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨124, true, (91819364747/200000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (53091/100000)⟩, ⟨34, true, (14206378709/50000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 30, 31, 32, 35, 36, 37, 38, 40, 44, 45, 47, 48, 49, 51, 52, 53, 54, 56, 58, 61, 64, 68, 69, 70, 75, 77, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(0,4,7), 6, 3,1, false⟩, [17, 78, 39, 92, 21, 20, 14], ⟨136, false, (105261/250000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 4,5, false⟩, [18, 79, 40, 93, 34, 12], ⟨456, true, (123103/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 4,9, false⟩, [19, 80, 41, 94, 33, 12], ⟨469, true, (159511/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 5,9, false⟩, [20, 81, 42, 95, 93, 84, 77], ⟨569, true, (126393/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,3, false⟩, [67, 14, 93, 36, 100, 92, 54], ⟨237, true, (14903/125000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 3,8, false⟩, [68, 15, 94, 37, 98, 89, 54], ⟨378, true, (104093/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [67, 4, 43, 8, 93, 90, 54], ⟨368, true, (98091/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,6, true⟩, [66, 79, 92, 53, 44, 58, 3], ⟨567, true, (80711/500000)⟩⟩]
def state23 : List Endpoint := [⟨567, true, (80711/500000)⟩, ⟨368, true, (98091/1000000)⟩, ⟨378, true, (104093/1000000)⟩, ⟨237, true, (14903/125000)⟩, ⟨569, true, (126393/1000000)⟩, ⟨469, true, (159511/1000000)⟩, ⟨456, true, (123103/1000000)⟩, ⟨136, false, (105261/250000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(2,9,1), 7, 6,8, true⟩, [67, 80, 93, 54, 15, 50, 79], ⟨678, true, (110737/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [67, 7, 91, 9, 30, 61, 39], ⟨16, true, (354351/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [68, 8, 92, 10, 5, 39, 51], ⟨267, true, (89137/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,9, true⟩, [69, 9, 93, 11, 61, 39, 56], ⟨269, true, (214679/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 7,9, true⟩, [70, 10, 94, 12, 24, 22, 86], ⟨679, true, (118777/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,1, false⟩, [31, 89, 48, 28, 31], ⟨137, false, (87309/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [33, 90, 93, 25, 109, 108, 35], ⟨37, true, (340921/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [34, 91, 94, 26, 67, 45], ⟨17, true, (36089/250000)⟩⟩]
def state24 : List Endpoint := [⟨17, true, (36089/250000)⟩, ⟨37, true, (340921/1000000)⟩, ⟨137, false, (87309/250000)⟩, ⟨679, true, (118777/1000000)⟩, ⟨269, true, (214679/1000000)⟩, ⟨267, true, (89137/500000)⟩, ⟨16, true, (354351/1000000)⟩, ⟨678, true, (110737/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [35, 92, 95, 27, 102, 43], ⟨127, true, (76891/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [36, 93, 96, 28, 75, 37], ⟨347, false, (496053/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 1,8, false⟩, [37, 94, 97, 29, 44, 43], ⟨178, true, (66691/500000)⟩⟩, ⟨.polynomial 53, [4, 108, 31], ⟨39, true, (548757/1000000)⟩⟩, ⟨.polynomial 103, [112, 67, 18], ⟨45, true, (492461/1000000)⟩⟩, ⟨.polynomial 54, [113, 11, 101], ⟨14, true, (540351/1000000)⟩⟩, ⟨.polynomial 104, [54, 111, 32], ⟨49, true, (698069/1000000)⟩⟩, ⟨.polynomial 55, [114, 7, 99], ⟨15, true, (82589/250000)⟩⟩]
def state25 : List Endpoint := [⟨15, true, (82589/250000)⟩, ⟨49, true, (698069/1000000)⟩, ⟨14, true, (540351/1000000)⟩, ⟨45, true, (492461/1000000)⟩, ⟨39, true, (548757/1000000)⟩, ⟨178, true, (66691/500000)⟩, ⟨347, false, (496053/1000000)⟩, ⟨127, true, (76891/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 58, [26, 13, 102], ⟨247, true, (369707/1000000)⟩⟩, ⟨.polynomial 59, [27, 13, 22], ⟨249, true, (472623/1000000)⟩⟩, ⟨.polynomial 60, [67, 9, 102], ⟨125, true, (427033/1000000)⟩⟩, ⟨.polynomial 105, [10, 112, 99], ⟨129, true, (169891/500000)⟩⟩, ⟨.polynomial 106, [28, 110, 26], ⟨345, true, (327991/1000000)⟩⟩, ⟨.polynomial 107, [29, 73, 109], ⟨134, true, (14881/31250)⟩⟩, ⟨.polynomial 61, [30, 43, 108], ⟨347, true, (357347/1000000)⟩⟩, ⟨.polynomial 62, [31, 74, 28], ⟨349, true, (446079/1000000)⟩⟩]
def state26 : List Endpoint := [⟨349, true, (446079/1000000)⟩, ⟨347, true, (357347/1000000)⟩, ⟨134, true, (14881/31250)⟩, ⟨345, true, (327991/1000000)⟩, ⟨129, true, (169891/500000)⟩, ⟨125, true, (427033/1000000)⟩, ⟨249, true, (472623/1000000)⟩, ⟨247, true, (369707/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 108, [67, 44, 104], ⟨139, true, (394179/1000000)⟩⟩, ⟨.polynomial 63, [44, 112, 109], ⟨145, true, (194353/500000)⟩⟩, ⟨.polynomial 64, [112, 111, 25], ⟨478, true, (296737/1000000)⟩⟩, ⟨.polynomial 65, [112, 32, 106], ⟨489, true, (345511/1000000)⟩⟩, ⟨.polynomial 66, [112, 28, 109], ⟨156, true, (173711/500000)⟩⟩, ⟨.polynomial 67, [110, 109, 24], ⟨169, true, (304777/1000000)⟩⟩, ⟨.polynomial 68, [19, 110, 47], ⟨189, true, (343809/1000000)⟩⟩, ⟨.polynomial 2, [135, 16, 73, 134, 104], ⟨24, true, (220591/1000000)⟩⟩]
def state27 : List Endpoint := [⟨24, true, (220591/1000000)⟩, ⟨189, true, (343809/1000000)⟩, ⟨169, true, (304777/1000000)⟩, ⟨156, true, (173711/500000)⟩, ⟨489, true, (345511/1000000)⟩, ⟨478, true, (296737/1000000)⟩, ⟨145, true, (194353/500000)⟩, ⟨139, true, (394179/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨24, true, (220591/1000000)⟩, ⟨189, true, (343809/1000000)⟩, ⟨169, true, (304777/1000000)⟩, ⟨156, true, (173711/500000)⟩, ⟨489, true, (345511/1000000)⟩, ⟨478, true, (296737/1000000)⟩, ⟨145, true, (194353/500000)⟩, ⟨139, true, (394179/1000000)⟩, ⟨349, true, (446079/1000000)⟩, ⟨347, true, (357347/1000000)⟩, ⟨134, true, (14881/31250)⟩, ⟨345, true, (327991/1000000)⟩, ⟨129, true, (169891/500000)⟩, ⟨125, true, (427033/1000000)⟩, ⟨249, true, (472623/1000000)⟩, ⟨247, true, (369707/1000000)⟩, ⟨15, true, (82589/250000)⟩, ⟨49, true, (698069/1000000)⟩, ⟨14, true, (540351/1000000)⟩, ⟨45, true, (492461/1000000)⟩, ⟨39, true, (548757/1000000)⟩, ⟨347, false, (496053/1000000)⟩, ⟨37, true, (340921/1000000)⟩, ⟨137, false, (87309/250000)⟩, ⟨267, true, (89137/500000)⟩, ⟨16, true, (354351/1000000)⟩, ⟨678, true, (110737/1000000)⟩, ⟨567, true, (80711/500000)⟩, ⟨368, true, (98091/1000000)⟩, ⟨378, true, (104093/1000000)⟩, ⟨569, true, (126393/1000000)⟩, ⟨136, false, (105261/250000)⟩, ⟨256, false, (36177/100000)⟩, ⟨69, false, (288739/500000)⟩, ⟨67, false, (166003/500000)⟩, ⟨56, false, (212773/500000)⟩, ⟨26, false, (438467/1000000)⟩, ⟨236, true, (20111/200000)⟩, ⟨479, true, (48529/250000)⟩, ⟨457, true, (101353/500000)⟩, ⟨357, true, (121149/500000)⟩, ⟨78, false, (279911/500000)⟩, ⟨47, false, (259003/500000)⟩, ⟨135, false, (342267/500000)⟩, ⟨145, false, (526847/1000000)⟩, ⟨134, false, (638757/1000000)⟩, ⟨13, true, (159259/500000)⟩, ⟨36, true, (56109/250000)⟩, ⟨28, true, (102907/1000000)⟩, ⟨26, true, (175779/1000000)⟩, ⟨148, true, (354313/1000000)⟩, ⟨47, true, (410953/1000000)⟩, ⟨29, true, (414117/1000000)⟩, ⟨34, false, (81803/125000)⟩, ⟨256, true, (137681/1000000)⟩, ⟨27, true, (228117/1000000)⟩, ⟨289, true, (59541/250000)⟩, ⟨358, true, (32173/250000)⟩, ⟨27, false, (360817/1000000)⟩, ⟨158, false, (825212458953/1000000000000)⟩, ⟨489, false, (166129968361/250000000000)⟩, ⟨149, false, (27055378927/50000000000)⟩, ⟨358, false, (46909/100000)⟩, ⟨345, false, (46909/100000)⟩, ⟨129, false, (54839494713/100000000000)⟩, ⟨249, false, (875981/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (218733/250000)⟩, ⟨49, false, (418888077819/500000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (206923610987/250000000000)⟩, ⟨38, false, (393401350097/1000000000000)⟩, ⟨29, false, (273408197/500000000)⟩, ⟨28, false, (354782865959/1000000000000)⟩, ⟨25, false, (798780791/1250000000)⟩, ⟨23, false, (4199907/19531250)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (53091/100000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨124, true, (91819364747/200000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (53091/100000)⟩, ⟨34, true, (14206378709/50000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 25, 26, 29, 30, 31, 32, 33, 34, 36, 39, 41, 43, 44, 45, 46, 48, 50, 51, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 66, 72, 74, 76, 77, 78, 80, 88, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 129, 130, 131, 132, 133, 134, 135, 136] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 109, [0, 93, 52, 19, 68], ⟨25, true, (39611/125000)⟩⟩, ⟨.polynomial 4, [100, 57, 53, 92, 74], ⟨239, true, (170983/1000000)⟩⟩, ⟨.polynomial 5, [101, 59, 99, 93, 73], ⟨235, true, (155929/1000000)⟩⟩, ⟨.polynomial 110, [49, 91, 99, 13, 56], ⟨138, true, (14117/125000)⟩⟩, ⟨.polynomial 72, [100, 12, 24, 92, 57], ⟨389, true, (1131/8000)⟩⟩, ⟨.polynomial 111, [2, 93, 96, 16, 67], ⟨234, true, (4797/50000)⟩⟩, ⟨.polynomial 73, [93, 34, 92, 2, 37], ⟨358, true, (148631/1000000)⟩⟩, ⟨.polynomial 74, [7, 89, 102, 22, 49], ⟨246, true, (52989/500000)⟩⟩]
def state28 : List Endpoint := [⟨246, true, (52989/500000)⟩, ⟨358, true, (148631/1000000)⟩, ⟨234, true, (4797/50000)⟩, ⟨389, true, (1131/8000)⟩, ⟨138, true, (14117/125000)⟩, ⟨235, true, (155929/1000000)⟩, ⟨239, true, (170983/1000000)⟩, ⟨25, true, (39611/125000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 75, [106, 90, 103, 17, 50], ⟨346, true, (57583/500000)⟩⟩, ⟨.polynomial 76, [107, 14, 60, 97, 30], ⟨48, true, (247009/1000000)⟩⟩, ⟨.polynomial 112, [105, 15, 0, 92, 52], ⟨468, true, (97621/1000000)⟩⟩, ⟨.polynomial 113, [106, 49, 28, 93, 53], ⟨469, true, (80089/500000)⟩⟩, ⟨.polynomial 77, [6, 17, 27, 100, 33], ⟨248, true, (126703/1000000)⟩⟩, ⟨.polynomial 9, [110, 16, 29, 99, 56], ⟨56, true, (157167/500000)⟩⟩, ⟨.polynomial 78, [111, 44, 107, 100, 49], ⟨359, true, (10933/50000)⟩⟩, ⟨.polynomial 114, [47, 58, 28, 101, 18], ⟨235, false, (299247/500000)⟩⟩]
def state29 : List Endpoint := [⟨235, false, (299247/500000)⟩, ⟨359, true, (10933/50000)⟩, ⟨56, true, (157167/500000)⟩, ⟨248, true, (126703/1000000)⟩, ⟨469, true, (80089/500000)⟩, ⟨468, true, (97621/1000000)⟩, ⟨48, true, (247009/1000000)⟩, ⟨346, true, (57583/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 115, [62, 66, 34, 12, 61], ⟨18, true, (34027/125000)⟩⟩, ⟨.polynomial 79, [35, 98, 33, 100, 61], ⟨17, true, (76849/500000)⟩⟩, ⟨.polynomial 116, [67, 21, 43, 72, 53], ⟨126, true, (51631/200000)⟩⟩, ⟨.polynomial 117, [54, 50, 44, 105, 22], ⟨36, false, (420869/1000000)⟩⟩, ⟨.polynomial 80, [115, 47, 6, 102, 54], ⟨456, true, (66633/500000)⟩⟩, ⟨.polynomial 118, [58, 24, 2, 107, 52], ⟨256, true, (139993/1000000)⟩⟩, ⟨.polynomial 12, [73, 111, 114, 37, 80], ⟨479, true, (201213/1000000)⟩⟩, ⟨.polynomial 81, [43, 112, 115, 21, 95], ⟨379, true, (12241/100000)⟩⟩]
def state30 : List Endpoint := [⟨379, true, (12241/100000)⟩, ⟨479, true, (201213/1000000)⟩, ⟨256, true, (139993/1000000)⟩, ⟨456, true, (66633/500000)⟩, ⟨36, false, (420869/1000000)⟩, ⟨126, true, (51631/200000)⟩, ⟨17, true, (76849/500000)⟩, ⟨18, true, (34027/125000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 13, [76, 109, 117, 38, 92], ⟨259, true, (40673/200000)⟩⟩, ⟨.polynomial 119, [38, 120, 28, 25, 3, 43, 94], ⟨126, true, (278257/1000000)⟩⟩, ⟨.polynomial 17, [57, 95, 113, 121, 112, 44, 29], ⟨34, false, (34341/62500)⟩⟩, ⟨.polynomial 17, [114, 122, 30, 125, 113, 45, 96], ⟨136, true, (35931/125000)⟩⟩, ⟨.polynomial 18, [114, 79, 55, 126, 68, 123, 97], ⟨367, true, (154517/1000000)⟩⟩, ⟨.polynomial 19, [115, 46, 59, 127, 14, 124, 98], ⟨369, true, (35121/200000)⟩⟩, ⟨.polynomial 20, [106, 48, 31, 125, 32, 20, 98], ⟨168, true, (188009/1000000)⟩⟩, ⟨.polynomial 82, [50, 120, 116, 86, 124, 46, 99], ⟨257, true, (203111/1000000)⟩⟩]
def state31 : List Endpoint := [⟨257, true, (203111/1000000)⟩, ⟨168, true, (188009/1000000)⟩, ⟨369, true, (35121/200000)⟩, ⟨367, true, (154517/1000000)⟩, ⟨136, true, (35931/125000)⟩, ⟨34, false, (34341/62500)⟩, ⟨126, true, (278257/1000000)⟩, ⟨259, true, (40673/200000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 83, [42, 80, 50, 123, 78, 19, 5], ⟨128, true, (254093/1000000)⟩⟩, ⟨.polynomial 84, [41, 81, 50, 124, 53, 20, 6], ⟨289, true, (328241/1000000)⟩⟩, ⟨.polynomial 120, [45, 1, 40, 125, 121, 21, 79], ⟨258, true, (36547/125000)⟩⟩, ⟨.polynomial 121, [38, 33, 7, 10, 121, 47, 78], ⟨269, true, (109169/500000)⟩⟩, ⟨.polynomial 26, [131, 76, 118, 133, 87, 122, 99], ⟨67, true, (234767/1000000)⟩⟩, ⟨.polynomial 122, [104, 82, 27, 44, 41, 83, 54], ⟨138, false, (503463/1000000)⟩⟩, ⟨.polynomial 29, [127, 56, 130, 128, 90, 121, 99], ⟨27, true, (60737/250000)⟩⟩, ⟨.polynomial 30, [36, 123, 125, 129, 76, 45, 84], ⟨256, true, (9421/62500)⟩⟩]
def state32 : List Endpoint := [⟨256, true, (9421/62500)⟩, ⟨27, true, (60737/250000)⟩, ⟨138, false, (503463/1000000)⟩, ⟨67, true, (234767/1000000)⟩, ⟨269, true, (109169/500000)⟩, ⟨258, true, (36547/125000)⟩, ⟨289, true, (328241/1000000)⟩, ⟨128, true, (254093/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨256, true, (9421/62500)⟩, ⟨27, true, (60737/250000)⟩, ⟨138, false, (503463/1000000)⟩, ⟨67, true, (234767/1000000)⟩, ⟨269, true, (109169/500000)⟩, ⟨258, true, (36547/125000)⟩, ⟨289, true, (328241/1000000)⟩, ⟨128, true, (254093/1000000)⟩, ⟨257, true, (203111/1000000)⟩, ⟨168, true, (188009/1000000)⟩, ⟨369, true, (35121/200000)⟩, ⟨367, true, (154517/1000000)⟩, ⟨136, true, (35931/125000)⟩, ⟨126, true, (278257/1000000)⟩, ⟨379, true, (12241/100000)⟩, ⟨479, true, (201213/1000000)⟩, ⟨456, true, (66633/500000)⟩, ⟨36, false, (420869/1000000)⟩, ⟨17, true, (76849/500000)⟩, ⟨18, true, (34027/125000)⟩, ⟨235, false, (299247/500000)⟩, ⟨359, true, (10933/50000)⟩, ⟨56, true, (157167/500000)⟩, ⟨469, true, (80089/500000)⟩, ⟨468, true, (97621/1000000)⟩, ⟨48, true, (247009/1000000)⟩, ⟨346, true, (57583/500000)⟩, ⟨246, true, (52989/500000)⟩, ⟨358, true, (148631/1000000)⟩, ⟨234, true, (4797/50000)⟩, ⟨389, true, (1131/8000)⟩, ⟨235, true, (155929/1000000)⟩, ⟨239, true, (170983/1000000)⟩, ⟨25, true, (39611/125000)⟩, ⟨24, true, (220591/1000000)⟩, ⟨156, true, (173711/500000)⟩, ⟨489, true, (345511/1000000)⟩, ⟨478, true, (296737/1000000)⟩, ⟨145, true, (194353/500000)⟩, ⟨14, true, (540351/1000000)⟩, ⟨39, true, (548757/1000000)⟩, ⟨347, false, (496053/1000000)⟩, ⟨37, true, (340921/1000000)⟩, ⟨137, false, (87309/250000)⟩, ⟨267, true, (89137/500000)⟩, ⟨678, true, (110737/1000000)⟩, ⟨368, true, (98091/1000000)⟩, ⟨378, true, (104093/1000000)⟩, ⟨69, false, (288739/500000)⟩, ⟨56, false, (212773/500000)⟩, ⟨26, false, (438467/1000000)⟩, ⟨236, true, (20111/200000)⟩, ⟨457, true, (101353/500000)⟩, ⟨357, true, (121149/500000)⟩, ⟨78, false, (279911/500000)⟩, ⟨134, false, (638757/1000000)⟩, ⟨13, true, (159259/500000)⟩, ⟨36, true, (56109/250000)⟩, ⟨28, true, (102907/1000000)⟩, ⟨26, true, (175779/1000000)⟩, ⟨47, true, (410953/1000000)⟩, ⟨29, true, (414117/1000000)⟩, ⟨27, false, (360817/1000000)⟩, ⟨158, false, (825212458953/1000000000000)⟩, ⟨489, false, (166129968361/250000000000)⟩, ⟨149, false, (27055378927/50000000000)⟩, ⟨129, false, (54839494713/100000000000)⟩, ⟨249, false, (875981/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (218733/250000)⟩, ⟨49, false, (418888077819/500000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (206923610987/250000000000)⟩, ⟨29, false, (273408197/500000000)⟩, ⟨28, false, (354782865959/1000000000000)⟩, ⟨25, false, (798780791/1250000000)⟩, ⟨23, false, (4199907/19531250)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (53091/100000)⟩, ⟨34, true, (14206378709/50000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 17, 19, 20, 22, 23, 24, 25, 26, 28, 29, 30, 31, 32, 33, 34, 35, 37, 38, 39, 40, 43, 44, 45, 46, 58, 60, 61, 62, 63, 64, 66, 68, 69, 73, 75, 76, 77, 79, 80, 81, 85, 86, 87, 88, 89, 91, 92, 98, 99, 100, 101, 104, 105, 106, 107, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 128, 129, 131, 132, 133, 134, 135, 136, 137, 138, 139] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 87, [96, 37, 28, 60, 95, 52, 41], ⟨58, true, (119681/250000)⟩⟩, ⟨.polynomial 123, [96, 16, 31, 61, 41, 38, 42], ⟨89, true, (483109/1000000)⟩⟩, ⟨.polynomial 88, [57, 51, 41, 89, 58, 18, 37], ⟨34, false, (51557/100000)⟩⟩, ⟨.polynomial 124, [36, 82, 3, 21, 62, 85, 52], ⟨127, true, (162111/1000000)⟩⟩, ⟨.polynomial 89, [100, 83, 91, 22, 61, 86, 53], ⟨137, true, (24833/125000)⟩⟩, ⟨.polynomial 90, [30, 83, 41, 23, 3, 89, 75], ⟨178, true, (36109/250000)⟩⟩, ⟨.polynomial 125, [103, 15, 45, 52, 62, 30, 61], ⟨68, true, (215287/1000000)⟩⟩, ⟨.polynomial 126, [104, 1, 46, 54, 63, 44, 62], ⟨78, true, (18767/62500)⟩⟩]
def state33 : List Endpoint := [⟨78, true, (18767/62500)⟩, ⟨68, true, (215287/1000000)⟩, ⟨178, true, (36109/250000)⟩, ⟨137, true, (24833/125000)⟩, ⟨127, true, (162111/1000000)⟩, ⟨34, false, (51557/100000)⟩, ⟨89, true, (483109/1000000)⟩, ⟨58, true, (119681/250000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 91, [13, 99, 7, 97, 66, 88, 83], ⟨789, true, (127197/1000000)⟩⟩, ⟨.polynomial 127, [85, 70, 81], ⟨239, false, (628613/1000000)⟩⟩, ⟨.polynomial 33, [11, 83, 99], ⟨79, false, (210869/1000000)⟩⟩, ⟨.polynomial 33, [12, 102, 100], ⟨29, true, (107237/250000)⟩⟩, ⟨.polynomial 128, [29, 60, 22], ⟨39, false, (411371/500000)⟩⟩, ⟨.polynomial 92, [55, 104, 27], ⟨39, true, (556331/1000000)⟩⟩, ⟨.polynomial 34, [108, 36, 30], ⟨45, true, (2703/5000)⟩⟩, ⟨.polynomial 36, [109, 18, 98], ⟨47, true, (420767/1000000)⟩⟩]
def state34 : List Endpoint := [⟨47, true, (420767/1000000)⟩, ⟨45, true, (2703/5000)⟩, ⟨39, true, (556331/1000000)⟩, ⟨39, false, (411371/500000)⟩, ⟨29, true, (107237/250000)⟩, ⟨79, false, (210869/1000000)⟩, ⟨239, false, (628613/1000000)⟩, ⟨789, true, (127197/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 93, [0, 107, 31], ⟨49, true, (35749/50000)⟩⟩, ⟨.polynomial 93, [1, 87, 108], ⟨479, false, (32401/100000)⟩⟩, ⟨.polynomial 94, [111, 36, 100], ⟨15, true, (169849/500000)⟩⟩, ⟨.polynomial 95, [11, 110, 10], ⟨89, true, (520469/1000000)⟩⟩, ⟨.polynomial 38, [47, 20, 36], ⟨245, true, (19499/50000)⟩⟩, ⟨.polynomial 129, [48, 34, 106], ⟨124, true, (95447/200000)⟩⟩, ⟨.polynomial 39, [49, 66, 105], ⟨247, true, (94313/250000)⟩⟩, ⟨.polynomial 96, [50, 27, 46], ⟨249, true, (242247/500000)⟩⟩]
def state35 : List Endpoint := [⟨249, true, (242247/500000)⟩, ⟨247, true, (94313/250000)⟩, ⟨124, true, (95447/200000)⟩, ⟨245, true, (19499/50000)⟩, ⟨89, true, (520469/1000000)⟩, ⟨15, true, (169849/500000)⟩, ⟨479, false, (32401/100000)⟩, ⟨49, true, (35749/50000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨249, true, (242247/500000)⟩, ⟨247, true, (94313/250000)⟩, ⟨124, true, (95447/200000)⟩, ⟨245, true, (19499/50000)⟩, ⟨89, true, (520469/1000000)⟩, ⟨15, true, (169849/500000)⟩, ⟨479, false, (32401/100000)⟩, ⟨49, true, (35749/50000)⟩, ⟨47, true, (420767/1000000)⟩, ⟨45, true, (2703/5000)⟩, ⟨39, true, (556331/1000000)⟩, ⟨39, false, (411371/500000)⟩, ⟨29, true, (107237/250000)⟩, ⟨79, false, (210869/1000000)⟩, ⟨239, false, (628613/1000000)⟩, ⟨68, true, (215287/1000000)⟩, ⟨137, true, (24833/125000)⟩, ⟨127, true, (162111/1000000)⟩, ⟨34, false, (51557/100000)⟩, ⟨256, true, (9421/62500)⟩, ⟨27, true, (60737/250000)⟩, ⟨138, false, (503463/1000000)⟩, ⟨67, true, (234767/1000000)⟩, ⟨289, true, (328241/1000000)⟩, ⟨128, true, (254093/1000000)⟩, ⟨257, true, (203111/1000000)⟩, ⟨369, true, (35121/200000)⟩, ⟨367, true, (154517/1000000)⟩, ⟨136, true, (35931/125000)⟩, ⟨456, true, (66633/500000)⟩, ⟨18, true, (34027/125000)⟩, ⟨235, false, (299247/500000)⟩, ⟨359, true, (10933/50000)⟩, ⟨56, true, (157167/500000)⟩, ⟨468, true, (97621/1000000)⟩, ⟨48, true, (247009/1000000)⟩, ⟨346, true, (57583/500000)⟩, ⟨358, true, (148631/1000000)⟩, ⟨234, true, (4797/50000)⟩, ⟨235, true, (155929/1000000)⟩, ⟨239, true, (170983/1000000)⟩, ⟨25, true, (39611/125000)⟩, ⟨24, true, (220591/1000000)⟩, ⟨156, true, (173711/500000)⟩, ⟨145, true, (194353/500000)⟩, ⟨14, true, (540351/1000000)⟩, ⟨137, false, (87309/250000)⟩, ⟨678, true, (110737/1000000)⟩, ⟨69, false, (288739/500000)⟩, ⟨26, false, (438467/1000000)⟩, ⟨236, true, (20111/200000)⟩, ⟨357, true, (121149/500000)⟩, ⟨78, false, (279911/500000)⟩, ⟨27, false, (360817/1000000)⟩, ⟨158, false, (825212458953/1000000000000)⟩, ⟨489, false, (166129968361/250000000000)⟩, ⟨149, false, (27055378927/50000000000)⟩, ⟨129, false, (54839494713/100000000000)⟩, ⟨249, false, (875981/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (218733/250000)⟩, ⟨49, false, (418888077819/500000000000)⟩, ⟨45, false, (69/100)⟩, ⟨29, false, (273408197/500000000)⟩, ⟨28, false, (354782865959/1000000000000)⟩, ⟨25, false, (798780791/1250000000)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (53091/100000)⟩, ⟨34, true, (14206378709/50000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 19, 20, 21, 24, 25, 26, 27, 30, 31, 32, 34, 35, 36, 40, 43, 44, 45, 46, 48, 49, 50, 52, 53, 55, 56, 57, 58, 59, 62, 63, 67, 69, 72, 74, 75, 77, 78, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 40, [25, 17, 71], ⟨125, true, (229111/500000)⟩⟩, ⟨.polynomial 130, [18, 79, 68], ⟨129, true, (348111/1000000)⟩⟩, ⟨.polynomial 97, [38, 78, 31], ⟨345, true, (42679/125000)⟩⟩, ⟨.polynomial 98, [39, 31, 77], ⟨134, true, (247807/500000)⟩⟩, ⟨.polynomial 41, [40, 31, 76], ⟨347, true, (362683/1000000)⟩⟩, ⟨.polynomial 131, [56, 21, 76], ⟨135, true, (266981/500000)⟩⟩, ⟨.polynomial 132, [78, 40, 53], ⟨478, true, (150679/500000)⟩⟩, ⟨.polynomial 133, [22, 56], ⟨268, true, (123013/1000000)⟩⟩]
def state36 : List Endpoint := [⟨268, true, (123013/1000000)⟩, ⟨478, true, (150679/500000)⟩, ⟨135, true, (266981/500000)⟩, ⟨347, true, (362683/1000000)⟩, ⟨134, true, (247807/500000)⟩, ⟨345, true, (42679/125000)⟩, ⟨129, true, (348111/1000000)⟩, ⟨125, true, (229111/500000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 100, [20, 56], ⟨26, true, (186809/1000000)⟩⟩, ⟨.polynomial 101, [29, 61], ⟨28, true, (54999/500000)⟩⟩, ⟨.polynomial 102, [20, 58], ⟨36, true, (48457/200000)⟩⟩, ⟨.polynomial 49, [16], ⟨13, true, (169849/500000)⟩⟩, ⟨.polynomial 50, [56], ⟨134, false, (305647/500000)⟩⟩, ⟨.polynomial 50, [9], ⟨145, false, (252193/500000)⟩⟩, ⟨.polynomial 51, [11], ⟨135, false, (82321/125000)⟩⟩, ⟨.polynomial 51, [9], ⟨345, false, (233019/500000)⟩⟩]
def state37 : List Endpoint := [⟨345, false, (233019/500000)⟩, ⟨135, false, (82321/125000)⟩, ⟨145, false, (252193/500000)⟩, ⟨134, false, (305647/500000)⟩, ⟨13, true, (169849/500000)⟩, ⟨36, true, (48457/200000)⟩, ⟨28, true, (54999/500000)⟩, ⟨26, true, (186809/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 0,4, true⟩, [79, 94, 96, 36, 58, 77], ⟨47, false, (515289/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 0,8, true⟩, [80, 95, 97, 37, 7, 77], ⟨78, false, (69827/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,5, false⟩, [81, 96, 98, 38, 102, 57, 50], ⟨357, true, (9903/40000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,6, false⟩, [82, 97, 99, 39, 8, 69, 45], ⟨367, true, (39501/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,9, false⟩, [83, 98, 100, 40, 30, 60], ⟨379, true, (61849/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [84, 99, 101, 41, 30, 24, 96], ⟨457, true, (109817/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,9, false⟩, [85, 100, 102, 42, 29, 22], ⟨479, true, (51/250)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 6,8, true⟩, [86, 101, 103, 43, 38, 15, 89], ⟨678, true, (59451/500000)⟩⟩]
def state38 : List Endpoint := [⟨678, true, (59451/500000)⟩, ⟨479, true, (51/250)⟩, ⟨457, true, (109817/500000)⟩, ⟨379, true, (61849/500000)⟩, ⟨367, true, (39501/250000)⟩, ⟨357, true, (9903/40000)⟩, ⟨78, false, (69827/125000)⟩, ⟨47, false, (515289/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 8,9, false⟩, [87, 102, 104, 44, 28, 47], ⟨789, true, (18043/125000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 0,5, false⟩, [8, 97, 47, 108, 87, 107], ⟨56, false, (53019/125000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 0,7, false⟩, [9, 98, 48, 109, 9], ⟨67, false, (329289/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 0,9, false⟩, [10, 99, 49, 110, 88, 40], ⟨69, false, (573429/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 2,4, false⟩, [11, 100, 50, 111, 70, 29], ⟨246, true, (107899/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 2,5, false⟩, [12, 101, 51, 112, 70, 88, 54], ⟨256, false, (173543/500000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 2,9, false⟩, [13, 102, 52, 113, 42, 88, 108], ⟨269, false, (465583/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 3,4, false⟩, [14, 103, 53, 114, 116, 26], ⟨346, true, (116737/1000000)⟩⟩]
def state39 : List Endpoint := [⟨346, true, (116737/1000000)⟩, ⟨269, false, (465583/1000000)⟩, ⟨256, false, (173543/500000)⟩, ⟨246, true, (107899/1000000)⟩, ⟨69, false, (573429/1000000)⟩, ⟨67, false, (329289/1000000)⟩, ⟨56, false, (53019/125000)⟩, ⟨789, true, (18043/125000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(0,4,7), 6, 3,1, false⟩, [15, 104, 54, 115, 20, 19, 78], ⟨136, false, (196181/500000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 4,5, false⟩, [16, 105, 55, 116, 42, 11], ⟨456, true, (137207/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 4,8, true⟩, [17, 106, 56, 117, 69, 27], ⟨468, true, (98969/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 4,9, false⟩, [18, 107, 57, 118, 42, 12], ⟨469, true, (82929/500000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 5,9, false⟩, [19, 108, 58, 119, 117, 111, 105], ⟨569, true, (126569/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 7,9, false⟩, [20, 109, 59, 120, 117, 43], ⟨679, false, (19027/100000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,3, false⟩, [99, 15, 118, 46, 124, 76, 78], ⟨237, true, (33123/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [98, 5, 58, 10, 118, 116, 76], ⟨368, true, (101699/1000000)⟩⟩]
def state40 : List Endpoint := [⟨368, true, (101699/1000000)⟩, ⟨237, true, (33123/250000)⟩, ⟨679, false, (19027/100000)⟩, ⟨569, true, (126569/1000000)⟩, ⟨469, true, (82929/500000)⟩, ⟨468, true, (98969/1000000)⟩, ⟨456, true, (137207/1000000)⟩, ⟨136, false, (196181/500000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(2,9,1), 7, 5,6, true⟩, [97, 107, 118, 57, 59, 83, 3], ⟨567, true, (4203/25000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [25, 7, 117, 9, 29, 86, 46], ⟨16, true, (379739/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [26, 8, 118, 10, 3, 43, 67], ⟨267, true, (12439/62500)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 7,9, true⟩, [27, 9, 119, 11, 22, 20, 112], ⟨679, true, (31047/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,1, false⟩, [29, 115, 60, 25, 29], ⟨137, false, (317993/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [31, 116, 118, 23, 130, 129, 33], ⟨37, true, (88457/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [32, 117, 119, 24, 91, 51], ⟨17, true, (32453/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [33, 118, 120, 25, 49, 46], ⟨127, true, (172481/1000000)⟩⟩]
def state41 : List Endpoint := [⟨127, true, (172481/1000000)⟩, ⟨17, true, (32453/200000)⟩, ⟨37, true, (88457/250000)⟩, ⟨137, false, (317993/1000000)⟩, ⟨679, true, (31047/250000)⟩, ⟨267, true, (12439/62500)⟩, ⟨16, true, (379739/1000000)⟩, ⟨567, true, (4203/25000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨127, true, (172481/1000000)⟩, ⟨17, true, (32453/200000)⟩, ⟨37, true, (88457/250000)⟩, ⟨137, false, (317993/1000000)⟩, ⟨679, true, (31047/250000)⟩, ⟨267, true, (12439/62500)⟩, ⟨16, true, (379739/1000000)⟩, ⟨567, true, (4203/25000)⟩, ⟨368, true, (101699/1000000)⟩, ⟨679, false, (19027/100000)⟩, ⟨569, true, (126569/1000000)⟩, ⟨469, true, (82929/500000)⟩, ⟨468, true, (98969/1000000)⟩, ⟨456, true, (137207/1000000)⟩, ⟨136, false, (196181/500000)⟩, ⟨346, true, (116737/1000000)⟩, ⟨269, false, (465583/1000000)⟩, ⟨256, false, (173543/500000)⟩, ⟨246, true, (107899/1000000)⟩, ⟨69, false, (573429/1000000)⟩, ⟨67, false, (329289/1000000)⟩, ⟨56, false, (53019/125000)⟩, ⟨789, true, (18043/125000)⟩, ⟨678, true, (59451/500000)⟩, ⟨479, true, (51/250)⟩, ⟨457, true, (109817/500000)⟩, ⟨379, true, (61849/500000)⟩, ⟨367, true, (39501/250000)⟩, ⟨357, true, (9903/40000)⟩, ⟨78, false, (69827/125000)⟩, ⟨47, false, (515289/1000000)⟩, ⟨345, false, (233019/500000)⟩, ⟨135, false, (82321/125000)⟩, ⟨145, false, (252193/500000)⟩, ⟨134, false, (305647/500000)⟩, ⟨13, true, (169849/500000)⟩, ⟨36, true, (48457/200000)⟩, ⟨26, true, (186809/1000000)⟩, ⟨129, true, (348111/1000000)⟩, ⟨124, true, (95447/200000)⟩, ⟨89, true, (520469/1000000)⟩, ⟨47, true, (420767/1000000)⟩, ⟨39, false, (411371/500000)⟩, ⟨29, true, (107237/250000)⟩, ⟨239, false, (628613/1000000)⟩, ⟨137, true, (24833/125000)⟩, ⟨34, false, (51557/100000)⟩, ⟨27, true, (60737/250000)⟩, ⟨138, false, (503463/1000000)⟩, ⟨67, true, (234767/1000000)⟩, ⟨289, true, (328241/1000000)⟩, ⟨128, true, (254093/1000000)⟩, ⟨257, true, (203111/1000000)⟩, ⟨369, true, (35121/200000)⟩, ⟨136, true, (35931/125000)⟩, ⟨18, true, (34027/125000)⟩, ⟨235, false, (299247/500000)⟩, ⟨56, true, (157167/500000)⟩, ⟨48, true, (247009/1000000)⟩, ⟨358, true, (148631/1000000)⟩, ⟨234, true, (4797/50000)⟩, ⟨239, true, (170983/1000000)⟩, ⟨27, false, (360817/1000000)⟩, ⟨158, false, (825212458953/1000000000000)⟩, ⟨489, false, (166129968361/250000000000)⟩, ⟨149, false, (27055378927/50000000000)⟩, ⟨129, false, (54839494713/100000000000)⟩, ⟨249, false, (875981/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (218733/250000)⟩, ⟨49, false, (418888077819/500000000000)⟩, ⟨45, false, (69/100)⟩, ⟨29, false, (273408197/500000000)⟩, ⟨28, false, (354782865959/1000000000000)⟩, ⟨25, false, (798780791/1250000000)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (53091/100000)⟩, ⟨34, true, (14206378709/50000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 39, 46, 50, 52, 56, 59, 60, 62, 64, 66, 68, 69, 70, 71, 72, 73, 74, 76, 78, 79, 81, 83, 85, 86, 88, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [33, 80, 82, 25, 31, 34], ⟨347, false, (2359/5000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [66, 77, 25, 83, 59, 56, 41], ⟨78, true, (303511/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 6, 2,3, false⟩, [66, 77, 13, 14, 62, 90, 63], ⟨236, true, (4201/40000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 6, 2,1, true⟩, [67, 78, 14, 15, 42, 54, 41], ⟨126, true, (74831/250000)⟩⟩, ⟨.polynomial 53, [6, 93, 30], ⟨39, true, (285263/500000)⟩⟩, ⟨.polynomial 103, [97, 62, 18], ⟨45, true, (544541/1000000)⟩⟩, ⟨.polynomial 54, [98, 12, 89], ⟨14, true, (565739/1000000)⟩⟩, ⟨.polynomial 104, [48, 96, 31], ⟨49, true, (717767/1000000)⟩⟩]
def state42 : List Endpoint := [⟨49, true, (717767/1000000)⟩, ⟨14, true, (565739/1000000)⟩, ⟨45, true, (544541/1000000)⟩, ⟨39, true, (285263/500000)⟩, ⟨126, true, (74831/250000)⟩, ⟨236, true, (4201/40000)⟩, ⟨78, true, (303511/1000000)⟩, ⟨347, false, (2359/5000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 55, [99, 9, 88], ⟨15, true, (69653/200000)⟩⟩, ⟨.polynomial 56, [58, 98, 13], ⟨69, true, (90391/200000)⟩⟩, ⟨.polynomial 57, [8, 99, 32], ⟨89, true, (108171/200000)⟩⟩, ⟨.polynomial 134, [29, 7, 94], ⟨124, true, (500223/1000000)⟩⟩, ⟨.polynomial 58, [30, 17, 93], ⟨247, true, (399923/1000000)⟩⟩, ⟨.polynomial 60, [65, 13, 93], ⟨125, true, (29287/62500)⟩⟩, ⟨.polynomial 106, [29, 99, 27], ⟨345, true, (5421/15625)⟩⟩, ⟨.polynomial 107, [30, 69, 98], ⟨134, true, (99437/200000)⟩⟩]
def state43 : List Endpoint := [⟨134, true, (99437/200000)⟩, ⟨345, true, (5421/15625)⟩, ⟨125, true, (29287/62500)⟩, ⟨247, true, (399923/1000000)⟩, ⟨124, true, (500223/1000000)⟩, ⟨89, true, (108171/200000)⟩, ⟨69, true, (90391/200000)⟩, ⟨15, true, (69653/200000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 61, [31, 43, 97], ⟨347, true, (367741/1000000)⟩⟩, ⟨.polynomial 62, [32, 70, 28], ⟨349, true, (2291/5000)⟩⟩, ⟨.polynomial 135, [46, 63, 98], ⟨135, true, (539239/1000000)⟩⟩, ⟨.polynomial 108, [64, 45, 95], ⟨139, true, (207681/500000)⟩⟩, ⟨.polynomial 63, [45, 102, 100], ⟨145, true, (202817/500000)⟩⟩, ⟨.polynomial 1, [103, 45, 97], ⟨149, true, (39/100)⟩⟩, ⟨.polynomial 64, [103, 34, 45], ⟨478, true, (310871/1000000)⟩⟩, ⟨.polynomial 65, [35, 34, 98], ⟨489, true, (357827/1000000)⟩⟩]
def state44 : List Endpoint := [⟨489, true, (357827/1000000)⟩, ⟨478, true, (310871/1000000)⟩, ⟨149, true, (39/100)⟩, ⟨145, true, (202817/500000)⟩, ⟨139, true, (207681/500000)⟩, ⟨135, true, (539239/1000000)⟩, ⟨349, true, (2291/5000)⟩, ⟨347, true, (367741/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 66, [104, 31, 101], ⟨156, true, (8853/25000)⟩⟩, ⟨.polynomial 67, [102, 101, 29], ⟨169, true, (77547/250000)⟩⟩, ⟨.polynomial 2, [121, 18, 69, 120, 68], ⟨24, true, (229267/1000000)⟩⟩, ⟨.polynomial 109, [0, 117, 70, 21, 97], ⟨25, true, (8879/25000)⟩⟩, ⟨.polynomial 4, [123, 78, 71, 116, 72], ⟨28, true, (56011/500000)⟩⟩, ⟨.polynomial 4, [124, 79, 72, 117, 102], ⟨239, true, (198483/1000000)⟩⟩, ⟨.polynomial 136, [125, 14, 65, 90, 76], ⟨123, true, (2389/15625)⟩⟩, ⟨.polynomial 5, [126, 90, 124, 119, 87], ⟨38, true, (105593/1000000)⟩⟩]
def state45 : List Endpoint := [⟨38, true, (105593/1000000)⟩, ⟨123, true, (2389/15625)⟩, ⟨239, true, (198483/1000000)⟩, ⟨28, true, (56011/500000)⟩, ⟨25, true, (8879/25000)⟩, ⟨24, true, (229267/1000000)⟩, ⟨169, true, (77547/250000)⟩, ⟨156, true, (8853/25000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨38, true, (105593/1000000)⟩, ⟨123, true, (2389/15625)⟩, ⟨239, true, (198483/1000000)⟩, ⟨28, true, (56011/500000)⟩, ⟨25, true, (8879/25000)⟩, ⟨24, true, (229267/1000000)⟩, ⟨169, true, (77547/250000)⟩, ⟨156, true, (8853/25000)⟩, ⟨489, true, (357827/1000000)⟩, ⟨478, true, (310871/1000000)⟩, ⟨149, true, (39/100)⟩, ⟨145, true, (202817/500000)⟩, ⟨139, true, (207681/500000)⟩, ⟨135, true, (539239/1000000)⟩, ⟨349, true, (2291/5000)⟩, ⟨347, true, (367741/1000000)⟩, ⟨134, true, (99437/200000)⟩, ⟨345, true, (5421/15625)⟩, ⟨125, true, (29287/62500)⟩, ⟨247, true, (399923/1000000)⟩, ⟨124, true, (500223/1000000)⟩, ⟨89, true, (108171/200000)⟩, ⟨69, true, (90391/200000)⟩, ⟨15, true, (69653/200000)⟩, ⟨49, true, (717767/1000000)⟩, ⟨14, true, (565739/1000000)⟩, ⟨45, true, (544541/1000000)⟩, ⟨39, true, (285263/500000)⟩, ⟨236, true, (4201/40000)⟩, ⟨347, false, (2359/5000)⟩, ⟨37, true, (88457/250000)⟩, ⟨137, false, (317993/1000000)⟩, ⟨679, true, (31047/250000)⟩, ⟨16, true, (379739/1000000)⟩, ⟨567, true, (4203/25000)⟩, ⟨368, true, (101699/1000000)⟩, ⟨679, false, (19027/100000)⟩, ⟨569, true, (126569/1000000)⟩, ⟨136, false, (196181/500000)⟩, ⟨269, false, (465583/1000000)⟩, ⟨256, false, (173543/500000)⟩, ⟨69, false, (573429/1000000)⟩, ⟨67, false, (329289/1000000)⟩, ⟨56, false, (53019/125000)⟩, ⟨678, true, (59451/500000)⟩, ⟨479, true, (51/250)⟩, ⟨357, true, (9903/40000)⟩, ⟨78, false, (69827/125000)⟩, ⟨47, false, (515289/1000000)⟩, ⟨135, false, (82321/125000)⟩, ⟨145, false, (252193/500000)⟩, ⟨134, false, (305647/500000)⟩, ⟨13, true, (169849/500000)⟩, ⟨36, true, (48457/200000)⟩, ⟨26, true, (186809/1000000)⟩, ⟨47, true, (420767/1000000)⟩, ⟨29, true, (107237/250000)⟩, ⟨34, false, (51557/100000)⟩, ⟨27, true, (60737/250000)⟩, ⟨138, false, (503463/1000000)⟩, ⟨289, true, (328241/1000000)⟩, ⟨27, false, (360817/1000000)⟩, ⟨158, false, (825212458953/1000000000000)⟩, ⟨489, false, (166129968361/250000000000)⟩, ⟨149, false, (27055378927/50000000000)⟩, ⟨129, false, (54839494713/100000000000)⟩, ⟨249, false, (875981/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (218733/250000)⟩, ⟨49, false, (418888077819/500000000000)⟩, ⟨45, false, (69/100)⟩, ⟨29, false, (273408197/500000000)⟩, ⟨25, false, (798780791/1250000000)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (53091/100000)⟩, ⟨34, true, (14206378709/50000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 31, 34, 35, 36, 38, 39, 40, 41, 42, 46, 48, 49, 51, 52, 53, 55, 56, 60, 61, 62, 64, 65, 66, 67, 68, 69, 73, 75, 78, 79, 80, 82, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.polynomial 110, [52, 84, 0, 16, 57], ⟨138, true, (163103/1000000)⟩⟩, ⟨.polynomial 137, [31, 85, 1, 16, 58], ⟨378, true, (6957/50000)⟩⟩, ⟨.polynomial 72, [2, 16, 29, 86, 59], ⟨389, true, (49189/250000)⟩⟩, ⟨.polynomial 138, [4, 87, 89, 19, 62], ⟨234, true, (120083/1000000)⟩⟩, ⟨.polynomial 139, [5, 87, 32, 17, 42], ⟨235, true, (9029/50000)⟩⟩, ⟨.polynomial 73, [18, 40, 88, 4, 43], ⟨358, true, (44607/250000)⟩⟩, ⟨.polynomial 75, [98, 85, 96, 21, 54], ⟨346, true, (2353/20000)⟩⟩, ⟨.polynomial 76, [99, 16, 62, 91, 36], ⟨48, true, (270153/1000000)⟩⟩]
def state46 : List Endpoint := [⟨48, true, (270153/1000000)⟩, ⟨346, true, (2353/20000)⟩, ⟨358, true, (44607/250000)⟩, ⟨235, true, (9029/50000)⟩, ⟨234, true, (120083/1000000)⟩, ⟨389, true, (49189/250000)⟩, ⟨378, true, (6957/50000)⟩, ⟨138, true, (163103/1000000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 140, [33, 17, 0, 88, 56], ⟨148, true, (24379/62500)⟩⟩, ⟨.polynomial 112, [99, 18, 1, 88, 57], ⟨468, true, (104863/1000000)⟩⟩, ⟨.polynomial 113, [100, 55, 34, 89, 58], ⟨469, true, (166361/1000000)⟩⟩, ⟨.polynomial 77, [7, 20, 30, 95, 40], ⟨248, true, (78977/500000)⟩⟩, ⟨.polynomial 9, [103, 19, 35, 95, 61], ⟨56, true, (334657/1000000)⟩⟩, ⟨.polynomial 78, [104, 50, 101, 96, 56], ⟨359, true, (219599/1000000)⟩⟩, ⟨.polynomial 114, [9, 21, 32, 97, 63], ⟨256, true, (20409/125000)⟩⟩, ⟨.polynomial 79, [40, 93, 38, 95, 65], ⟨17, true, (84263/500000)⟩⟩]
def state47 : List Endpoint := [⟨17, true, (84263/500000)⟩, ⟨256, true, (20409/125000)⟩, ⟨359, true, (219599/1000000)⟩, ⟨56, true, (334657/1000000)⟩, ⟨248, true, (78977/500000)⟩, ⟨469, true, (166361/1000000)⟩, ⟨468, true, (104863/1000000)⟩, ⟨148, true, (24379/62500)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 116, [70, 23, 49, 1, 59], ⟨126, true, (15107/50000)⟩⟩, ⟨.polynomial 117, [60, 55, 50, 100, 24], ⟨36, false, (370229/1000000)⟩⟩, ⟨.polynomial 80, [108, 52, 5, 97, 60], ⟨456, true, (141997/1000000)⟩⟩, ⟨.polynomial 118, [59, 57, 2, 102, 26], ⟨236, false, (15261/50000)⟩⟩, ⟨.polynomial 12, [75, 105, 107, 39, 81], ⟨479, true, (211531/1000000)⟩⟩, ⟨.polynomial 141, [51, 30, 76, 19, 50], ⟨78, true, (89307/250000)⟩⟩, ⟨.polynomial 142, [6, 31, 0, 102, 70], ⟨178, true, (166143/1000000)⟩⟩, ⟨.polynomial 81, [50, 108, 110, 25, 94], ⟨379, true, (130789/1000000)⟩⟩]
def state48 : List Endpoint := [⟨379, true, (130789/1000000)⟩, ⟨178, true, (166143/1000000)⟩, ⟨78, true, (89307/250000)⟩, ⟨479, true, (211531/1000000)⟩, ⟨236, false, (15261/50000)⟩, ⟨456, true, (141997/1000000)⟩, ⟨36, false, (370229/1000000)⟩, ⟨126, true, (15107/50000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 143, [111, 84, 45, 109, 95], ⟨789, true, (147811/1000000)⟩⟩, ⟨.polynomial 17, [63, 95, 38, 115, 108, 50, 32], ⟨34, false, (237161/500000)⟩⟩, ⟨.polynomial 17, [39, 116, 33, 118, 109, 51, 96], ⟨136, true, (294751/1000000)⟩⟩, ⟨.polynomial 18, [110, 82, 61, 119, 73, 117, 97], ⟨367, true, (159309/1000000)⟩⟩, ⟨.polynomial 19, [111, 52, 65, 120, 14, 118, 98], ⟨369, true, (178459/1000000)⟩⟩, ⟨.polynomial 144, [104, 21, 73, 54, 6, 119, 77], ⟨168, true, (104643/500000)⟩⟩, ⟨.polynomial 145, [37, 60, 3, 119, 113, 14, 79], ⟨67, true, (255679/1000000)⟩⟩, ⟨.polynomial 82, [57, 116, 113, 89, 119, 50, 100], ⟨257, true, (220601/1000000)⟩⟩]
def state49 : List Endpoint := [⟨257, true, (220601/1000000)⟩, ⟨67, true, (255679/1000000)⟩, ⟨168, true, (104643/500000)⟩, ⟨369, true, (178459/1000000)⟩, ⟨367, true, (159309/1000000)⟩, ⟨136, true, (294751/1000000)⟩, ⟨34, false, (237161/500000)⟩, ⟨789, true, (147811/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 83, [48, 35, 57, 118, 84, 20, 6], ⟨128, true, (85367/250000)⟩⟩, ⟨.polynomial 84, [47, 36, 57, 119, 60, 21, 7], ⟨289, true, (438937/1000000)⟩⟩, ⟨.polynomial 146, [124, 0, 23, 37, 56, 22, 103], ⟨268, true, (156181/1000000)⟩⟩, ⟨.polynomial 120, [52, 2, 46, 121, 48, 23, 86], ⟨258, true, (394849/1000000)⟩⟩, ⟨.polynomial 122, [104, 87, 28, 48, 44, 88, 60], ⟨138, false, (419463/1000000)⟩⟩, ⟨.polynomial 29, [122, 62, 124, 57, 93, 117, 101], ⟨27, true, (256929/1000000)⟩⟩, ⟨.polynomial 147, [41, 48, 4, 63, 94, 29, 106], ⟨124, true, (131247/250000)⟩⟩, ⟨.polynomial 148, [130, 30, 33, 64, 39, 50, 90], ⟨58, true, (57397/100000)⟩⟩]
def state50 : List Endpoint := [⟨58, true, (57397/100000)⟩, ⟨124, true, (131247/250000)⟩, ⟨27, true, (256929/1000000)⟩, ⟨138, false, (419463/1000000)⟩, ⟨258, true, (394849/1000000)⟩, ⟨268, true, (156181/1000000)⟩, ⟨289, true, (438937/1000000)⟩, ⟨128, true, (85367/250000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨58, true, (57397/100000)⟩, ⟨124, true, (131247/250000)⟩, ⟨27, true, (256929/1000000)⟩, ⟨138, false, (419463/1000000)⟩, ⟨258, true, (394849/1000000)⟩, ⟨268, true, (156181/1000000)⟩, ⟨289, true, (438937/1000000)⟩, ⟨128, true, (85367/250000)⟩, ⟨257, true, (220601/1000000)⟩, ⟨67, true, (255679/1000000)⟩, ⟨168, true, (104643/500000)⟩, ⟨369, true, (178459/1000000)⟩, ⟨367, true, (159309/1000000)⟩, ⟨136, true, (294751/1000000)⟩, ⟨789, true, (147811/1000000)⟩, ⟨379, true, (130789/1000000)⟩, ⟨479, true, (211531/1000000)⟩, ⟨236, false, (15261/50000)⟩, ⟨456, true, (141997/1000000)⟩, ⟨36, false, (370229/1000000)⟩, ⟨17, true, (84263/500000)⟩, ⟨359, true, (219599/1000000)⟩, ⟨56, true, (334657/1000000)⟩, ⟨469, true, (166361/1000000)⟩, ⟨468, true, (104863/1000000)⟩, ⟨148, true, (24379/62500)⟩, ⟨48, true, (270153/1000000)⟩, ⟨346, true, (2353/20000)⟩, ⟨358, true, (44607/250000)⟩, ⟨235, true, (9029/50000)⟩, ⟨234, true, (120083/1000000)⟩, ⟨389, true, (49189/250000)⟩, ⟨378, true, (6957/50000)⟩, ⟨38, true, (105593/1000000)⟩, ⟨123, true, (2389/15625)⟩, ⟨239, true, (198483/1000000)⟩, ⟨28, true, (56011/500000)⟩, ⟨25, true, (8879/25000)⟩, ⟨24, true, (229267/1000000)⟩, ⟨169, true, (77547/250000)⟩, ⟨156, true, (8853/25000)⟩, ⟨489, true, (357827/1000000)⟩, ⟨478, true, (310871/1000000)⟩, ⟨149, true, (39/100)⟩, ⟨145, true, (202817/500000)⟩, ⟨125, true, (29287/62500)⟩, ⟨14, true, (565739/1000000)⟩, ⟨39, true, (285263/500000)⟩, ⟨37, true, (88457/250000)⟩, ⟨137, false, (317993/1000000)⟩, ⟨679, true, (31047/250000)⟩, ⟨16, true, (379739/1000000)⟩, ⟨368, true, (101699/1000000)⟩, ⟨679, false, (19027/100000)⟩, ⟨269, false, (465583/1000000)⟩, ⟨69, false, (573429/1000000)⟩, ⟨56, false, (53019/125000)⟩, ⟨678, true, (59451/500000)⟩, ⟨357, true, (9903/40000)⟩, ⟨78, false, (69827/125000)⟩, ⟨135, false, (82321/125000)⟩, ⟨134, false, (305647/500000)⟩, ⟨13, true, (169849/500000)⟩, ⟨36, true, (48457/200000)⟩, ⟨26, true, (186809/1000000)⟩, ⟨29, true, (107237/250000)⟩, ⟨27, false, (360817/1000000)⟩, ⟨158, false, (825212458953/1000000000000)⟩, ⟨489, false, (166129968361/250000000000)⟩, ⟨149, false, (27055378927/50000000000)⟩, ⟨129, false, (54839494713/100000000000)⟩, ⟨249, false, (875981/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (218733/250000)⟩, ⟨49, false, (418888077819/500000000000)⟩, ⟨45, false, (69/100)⟩, ⟨29, false, (273408197/500000000)⟩, ⟨25, false, (798780791/1250000000)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (53091/100000)⟩, ⟨34, true, (14206378709/50000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 19, 20, 21, 22, 24, 26, 27, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 58, 65, 67, 70, 71, 72, 73, 75, 76, 79, 81, 83, 84, 86, 87, 89, 91, 92, 93, 94, 96, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.polynomial 149, [33, 43, 31, 46, 47, 25, 61], ⟨89, true, (61351/100000)⟩⟩, ⟨.polynomial 150, [37, 24, 7, 96, 66, 25, 74], ⟨246, true, (59683/500000)⟩⟩, ⟨.polynomial 151, [7, 84, 80, 47, 8, 42, 69], ⟨269, true, (25877/100000)⟩⟩, ⟨.polynomial 152, [56, 63, 15, 85, 14, 86, 43], ⟨379, false, (132573/500000)⟩⟩, ⟨.polynomial 88, [65, 60, 50, 92, 66, 22, 44], ⟨34, false, (111849/250000)⟩⟩, ⟨.polynomial 153, [35, 45, 6, 93, 39, 23, 66], ⟨256, true, (184949/1000000)⟩⟩, ⟨.polynomial 154, [42, 45, 12, 57, 71, 16, 79], ⟨126, true, (83207/250000)⟩⟩, ⟨.polynomial 124, [44, 87, 1, 27, 71, 90, 63], ⟨127, true, (192317/1000000)⟩⟩]
def state51 : List Endpoint := [⟨127, true, (192317/1000000)⟩, ⟨126, true, (83207/250000)⟩, ⟨256, true, (184949/1000000)⟩, ⟨34, false, (111849/250000)⟩, ⟨379, false, (132573/500000)⟩, ⟨269, true, (25877/100000)⟩, ⟨246, true, (59683/500000)⟩, ⟨89, true, (61351/100000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 89, [104, 88, 96, 28, 71, 91, 64], ⟨137, true, (103241/500000)⟩⟩, ⟨.polynomial 90, [35, 88, 50, 29, 8, 94, 83], ⟨178, true, (170073/1000000)⟩⟩, ⟨.polynomial 155, [46, 60, 16, 19, 75, 67, 83], ⟨267, true, (202463/1000000)⟩⟩, ⟨.polynomial 125, [108, 21, 57, 63, 73, 35, 72], ⟨68, true, (62417/250000)⟩⟩, ⟨.polynomial 126, [109, 2, 58, 44, 74, 54, 73], ⟨78, true, (95143/250000)⟩⟩, ⟨.polynomial 126, [74, 72, 110, 3, 75, 55, 59], ⟨378, false, (331521/1000000)⟩⟩, ⟨.polynomial 156, [112, 28, 105, 106, 47, 104, 10], ⟨28, true, (121501/1000000)⟩⟩, ⟨.polynomial 91, [19, 107, 15, 105, 0, 96, 92], ⟨789, true, (79339/500000)⟩⟩]
def state52 : List Endpoint := [⟨789, true, (79339/500000)⟩, ⟨28, true, (121501/1000000)⟩, ⟨378, false, (331521/1000000)⟩, ⟨78, true, (95143/250000)⟩, ⟨68, true, (62417/250000)⟩, ⟨267, true, (202463/1000000)⟩, ⟨178, true, (170073/1000000)⟩, ⟨137, true, (103241/500000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 157, [56, 31, 29, 97, 104, 95, 76], ⟨679, true, (125083/1000000)⟩⟩, ⟨.polynomial 33, [19, 109, 107], ⟨29, true, (442929/1000000)⟩⟩, ⟨.polynomial 128, [37, 73, 29], ⟨39, false, (765199/1000000)⟩⟩, ⟨.polynomial 92, [67, 111, 34], ⟨39, true, (577617/1000000)⟩⟩, ⟨.polynomial 34, [115, 42, 38], ⟨45, true, (284827/500000)⟩⟩, ⟨.polynomial 158, [67, 95, 64], ⟨19, true, (58981/500000)⟩⟩, ⟨.polynomial 36, [117, 31, 106], ⟨47, true, (441679/1000000)⟩⟩, ⟨.polynomial 93, [0, 97, 39], ⟨79, false, (184567/1000000)⟩⟩]
def state53 : List Endpoint := [⟨79, false, (184567/1000000)⟩, ⟨47, true, (441679/1000000)⟩, ⟨19, true, (58981/500000)⟩, ⟨45, true, (284827/500000)⟩, ⟨39, true, (577617/1000000)⟩, ⟨39, false, (765199/1000000)⟩, ⟨29, true, (442929/1000000)⟩, ⟨679, true, (125083/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨79, false, (184567/1000000)⟩, ⟨47, true, (441679/1000000)⟩, ⟨19, true, (58981/500000)⟩, ⟨45, true, (284827/500000)⟩, ⟨39, true, (577617/1000000)⟩, ⟨39, false, (765199/1000000)⟩, ⟨29, true, (442929/1000000)⟩, ⟨679, true, (125083/1000000)⟩, ⟨789, true, (79339/500000)⟩, ⟨28, true, (121501/1000000)⟩, ⟨378, false, (331521/1000000)⟩, ⟨78, true, (95143/250000)⟩, ⟨68, true, (62417/250000)⟩, ⟨267, true, (202463/1000000)⟩, ⟨137, true, (103241/500000)⟩, ⟨127, true, (192317/1000000)⟩, ⟨126, true, (83207/250000)⟩, ⟨256, true, (184949/1000000)⟩, ⟨34, false, (111849/250000)⟩, ⟨269, true, (25877/100000)⟩, ⟨246, true, (59683/500000)⟩, ⟨27, true, (256929/1000000)⟩, ⟨138, false, (419463/1000000)⟩, ⟨268, true, (156181/1000000)⟩, ⟨289, true, (438937/1000000)⟩, ⟨128, true, (85367/250000)⟩, ⟨257, true, (220601/1000000)⟩, ⟨67, true, (255679/1000000)⟩, ⟨369, true, (178459/1000000)⟩, ⟨367, true, (159309/1000000)⟩, ⟨136, true, (294751/1000000)⟩, ⟨479, true, (211531/1000000)⟩, ⟨236, false, (15261/50000)⟩, ⟨456, true, (141997/1000000)⟩, ⟨17, true, (84263/500000)⟩, ⟨359, true, (219599/1000000)⟩, ⟨469, true, (166361/1000000)⟩, ⟨468, true, (104863/1000000)⟩, ⟨48, true, (270153/1000000)⟩, ⟨346, true, (2353/20000)⟩, ⟨358, true, (44607/250000)⟩, ⟨235, true, (9029/50000)⟩, ⟨234, true, (120083/1000000)⟩, ⟨389, true, (49189/250000)⟩, ⟨38, true, (105593/1000000)⟩, ⟨239, true, (198483/1000000)⟩, ⟨25, true, (8879/25000)⟩, ⟨24, true, (229267/1000000)⟩, ⟨156, true, (8853/25000)⟩, ⟨145, true, (202817/500000)⟩, ⟨14, true, (565739/1000000)⟩, ⟨137, false, (317993/1000000)⟩, ⟨269, false, (465583/1000000)⟩, ⟨56, false, (53019/125000)⟩, ⟨678, true, (59451/500000)⟩, ⟨357, true, (9903/40000)⟩, ⟨27, false, (360817/1000000)⟩, ⟨489, false, (166129968361/250000000000)⟩, ⟨149, false, (27055378927/50000000000)⟩, ⟨129, false, (54839494713/100000000000)⟩, ⟨249, false, (875981/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (218733/250000)⟩, ⟨49, false, (418888077819/500000000000)⟩, ⟨45, false, (69/100)⟩, ⟨29, false, (273408197/500000000)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (53091/100000)⟩, ⟨34, true, (14206378709/50000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 21, 22, 26, 27, 29, 30, 31, 32, 33, 35, 36, 37, 40, 41, 42, 44, 45, 47, 48, 50, 51, 52, 53, 54, 55, 57, 59, 61, 62, 64, 68, 70, 73, 78, 80, 81, 82, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.polynomial 93, [1, 80, 31], ⟨49, true, (74621/100000)⟩⟩, ⟨.polynomial 93, [2, 64, 81], ⟨479, false, (151549/500000)⟩⟩, ⟨.polynomial 94, [84, 36, 73], ⟨15, true, (177263/500000)⟩⟩, ⟨.polynomial 37, [30, 83, 10], ⟨69, true, (236881/500000)⟩⟩, ⟨.polynomial 95, [15, 84, 12], ⟨89, true, (2529/4000)⟩⟩, ⟨.polynomial 38, [25, 22, 38], ⟨245, true, (55789/125000)⟩⟩, ⟨.polynomial 129, [26, 22, 80], ⟨124, true, (272597/500000)⟩⟩, ⟨.polynomial 39, [27, 20, 79], ⟨247, true, (414829/1000000)⟩⟩]
def state54 : List Endpoint := [⟨247, true, (414829/1000000)⟩, ⟨124, true, (272597/500000)⟩, ⟨245, true, (55789/125000)⟩, ⟨89, true, (2529/4000)⟩, ⟨69, true, (236881/500000)⟩, ⟨15, true, (177263/500000)⟩, ⟨479, false, (151549/500000)⟩, ⟨49, true, (74621/100000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 96, [28, 27, 44], ⟨249, true, (544497/1000000)⟩⟩, ⟨.polynomial 40, [35, 24, 80], ⟨125, true, (252959/500000)⟩⟩, ⟨.polynomial 130, [25, 88, 77], ⟨129, true, (378317/1000000)⟩⟩, ⟨.polynomial 97, [50, 87, 44], ⟨345, true, (352647/1000000)⟩⟩, ⟨.polynomial 98, [51, 42, 86], ⟨134, true, (505401/1000000)⟩⟩, ⟨.polynomial 41, [52, 42, 85], ⟨347, true, (369959/1000000)⟩⟩, ⟨.polynomial 131, [69, 28, 85], ⟨135, true, (547057/1000000)⟩⟩, ⟨.polynomial 132, [87, 52, 69], ⟨478, true, (63353/200000)⟩⟩]
def state55 : List Endpoint := [⟨478, true, (63353/200000)⟩, ⟨135, true, (547057/1000000)⟩, ⟨347, true, (369959/1000000)⟩, ⟨134, true, (505401/1000000)⟩, ⟨345, true, (352647/1000000)⟩, ⟨129, true, (378317/1000000)⟩, ⟨125, true, (252959/500000)⟩, ⟨249, true, (544497/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 159, [53, 52, 82], ⟨489, true, (5691/15625)⟩⟩, ⟨.polynomial 160, [63, 70], ⟨26, true, (41581/200000)⟩⟩, ⟨.polynomial 161, [50, 70], ⟨239, false, (140039/250000)⟩⟩, ⟨.polynomial 49, [16], ⟨13, true, (177263/500000)⟩⟩, ⟨.polynomial 50, [69], ⟨134, false, (297183/500000)⟩⟩, ⟨.polynomial 50, [8], ⟨145, false, (494599/1000000)⟩⟩, ⟨.polynomial 51, [10], ⟨135, false, (647353/1000000)⟩⟩, ⟨.polynomial 51, [8], ⟨345, false, (452943/1000000)⟩⟩]
def state56 : List Endpoint := [⟨345, false, (452943/1000000)⟩, ⟨135, false, (647353/1000000)⟩, ⟨145, false, (494599/1000000)⟩, ⟨134, false, (297183/500000)⟩, ⟨13, true, (177263/500000)⟩, ⟨239, false, (140039/250000)⟩, ⟨26, true, (41581/200000)⟩, ⟨489, true, (5691/15625)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 0,4, true⟩, [89, 102, 104, 45, 71, 87], ⟨47, false, (256907/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 0,8, true⟩, [90, 103, 105, 46, 34, 87], ⟨78, false, (556659/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,5, false⟩, [91, 104, 106, 47, 110, 67, 61], ⟨357, true, (4039/15625)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,9, false⟩, [92, 105, 107, 48, 31, 72], ⟨379, true, (26399/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [93, 106, 108, 49, 31, 22, 103], ⟨457, true, (58539/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,9, false⟩, [94, 107, 109, 50, 28, 20], ⟨479, true, (219517/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 6,8, true⟩, [95, 108, 110, 51, 42, 53, 96], ⟨678, true, (13039/100000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 8,9, false⟩, [96, 109, 111, 52, 26, 55], ⟨789, true, (91091/500000)⟩⟩]
def state57 : List Endpoint := [⟨789, true, (91091/500000)⟩, ⟨678, true, (13039/100000)⟩, ⟨479, true, (219517/1000000)⟩, ⟨457, true, (58539/250000)⟩, ⟨379, true, (26399/200000)⟩, ⟨357, true, (4039/15625)⟩, ⟨78, false, (556659/1000000)⟩, ⟨47, false, (256907/500000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨789, true, (91091/500000)⟩, ⟨678, true, (13039/100000)⟩, ⟨479, true, (219517/1000000)⟩, ⟨457, true, (58539/250000)⟩, ⟨379, true, (26399/200000)⟩, ⟨357, true, (4039/15625)⟩, ⟨78, false, (556659/1000000)⟩, ⟨47, false, (256907/500000)⟩, ⟨345, false, (452943/1000000)⟩, ⟨135, false, (647353/1000000)⟩, ⟨145, false, (494599/1000000)⟩, ⟨134, false, (297183/500000)⟩, ⟨13, true, (177263/500000)⟩, ⟨239, false, (140039/250000)⟩, ⟨26, true, (41581/200000)⟩, ⟨489, true, (5691/15625)⟩, ⟨478, true, (63353/200000)⟩, ⟨347, true, (369959/1000000)⟩, ⟨129, true, (378317/1000000)⟩, ⟨125, true, (252959/500000)⟩, ⟨247, true, (414829/1000000)⟩, ⟨124, true, (272597/500000)⟩, ⟨69, true, (236881/500000)⟩, ⟨15, true, (177263/500000)⟩, ⟨479, false, (151549/500000)⟩, ⟨49, true, (74621/100000)⟩, ⟨79, false, (184567/1000000)⟩, ⟨47, true, (441679/1000000)⟩, ⟨19, true, (58981/500000)⟩, ⟨45, true, (284827/500000)⟩, ⟨39, false, (765199/1000000)⟩, ⟨29, true, (442929/1000000)⟩, ⟨378, false, (331521/1000000)⟩, ⟨78, true, (95143/250000)⟩, ⟨137, true, (103241/500000)⟩, ⟨127, true, (192317/1000000)⟩, ⟨256, true, (184949/1000000)⟩, ⟨34, false, (111849/250000)⟩, ⟨246, true, (59683/500000)⟩, ⟨138, false, (419463/1000000)⟩, ⟨289, true, (438937/1000000)⟩, ⟨128, true, (85367/250000)⟩, ⟨257, true, (220601/1000000)⟩, ⟨67, true, (255679/1000000)⟩, ⟨369, true, (178459/1000000)⟩, ⟨136, true, (294751/1000000)⟩, ⟨48, true, (270153/1000000)⟩, ⟨358, true, (44607/250000)⟩, ⟨234, true, (120083/1000000)⟩, ⟨389, true, (49189/250000)⟩, ⟨38, true, (105593/1000000)⟩, ⟨239, true, (198483/1000000)⟩, ⟨24, true, (229267/1000000)⟩, ⟨156, true, (8853/25000)⟩, ⟨14, true, (565739/1000000)⟩, ⟨137, false, (317993/1000000)⟩, ⟨27, false, (360817/1000000)⟩, ⟨489, false, (166129968361/250000000000)⟩, ⟨149, false, (27055378927/50000000000)⟩, ⟨129, false, (54839494713/100000000000)⟩, ⟨249, false, (875981/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (218733/250000)⟩, ⟨49, false, (418888077819/500000000000)⟩, ⟨45, false, (69/100)⟩, ⟨29, false, (273408197/500000000)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (53091/100000)⟩, ⟨34, true, (14206378709/50000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 21, 22, 24, 25, 28, 29, 30, 31, 32, 33, 34, 35, 37, 38, 42, 43, 46, 47, 49, 50, 52, 54, 56, 57, 58, 59, 60, 62, 70, 72, 74, 75, 76, 77, 79, 80, 82, 83, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(0,4,7), 6, 0,5, false⟩, [7, 72, 43, 83, 64, 82], ⟨56, false, (105847/250000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 0,7, false⟩, [8, 73, 44, 84, 8], ⟨67, false, (163907/500000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 0,9, false⟩, [9, 74, 45, 85, 65, 28], ⟨69, false, (567909/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 2,9, false⟩, [10, 75, 46, 86, 34, 63, 81], ⟨269, false, (739/1600)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 3,4, false⟩, [11, 76, 47, 87, 89, 21], ⟨346, true, (118389/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 3,1, false⟩, [12, 77, 48, 88, 17, 16, 60], ⟨136, false, (186297/500000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 4,5, false⟩, [13, 78, 49, 89, 35, 9], ⟨456, true, (145489/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 4,8, true⟩, [14, 79, 50, 90, 53, 23], ⟨468, true, (106231/1000000)⟩⟩]
def state58 : List Endpoint := [⟨468, true, (106231/1000000)⟩, ⟨456, true, (145489/1000000)⟩, ⟨136, false, (186297/500000)⟩, ⟨346, true, (118389/1000000)⟩, ⟨269, false, (739/1600)⟩, ⟨69, false, (567909/1000000)⟩, ⟨67, false, (163907/500000)⟩, ⟨56, false, (105847/250000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(0,4,7), 6, 4,9, false⟩, [15, 80, 51, 91, 33, 10], ⟨469, true, (34959/200000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 5,9, false⟩, [16, 81, 52, 92, 90, 84, 78], ⟨569, true, (25333/200000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 7,9, false⟩, [17, 82, 53, 93, 90, 34], ⟨679, false, (5517/31250)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,3, false⟩, [74, 2, 33, 94, 97, 59, 62], ⟨236, true, (15003/125000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 0,2, false⟩, [75, 14, 92, 39, 64, 43], ⟨27, true, (64741/250000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,3, false⟩, [76, 15, 93, 40, 99, 61, 64], ⟨237, true, (151617/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 3,8, false⟩, [77, 16, 94, 41, 64, 91, 63], ⟨378, true, (151/1000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 8,9, true⟩, [78, 17, 95, 42, 77, 30], ⟨789, false, (69027/250000)⟩⟩]
def state59 : List Endpoint := [⟨789, false, (69027/250000)⟩, ⟨378, true, (151/1000)⟩, ⟨237, true, (151617/1000000)⟩, ⟨27, true, (64741/250000)⟩, ⟨236, true, (15003/125000)⟩, ⟨679, false, (5517/31250)⟩, ⟨569, true, (25333/200000)⟩, ⟨469, true, (34959/200000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [77, 9, 52, 54, 95, 93, 63], ⟨368, true, (53889/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,6, true⟩, [76, 84, 95, 52, 53, 70, 7], ⟨567, true, (87561/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [26, 11, 94, 13, 30, 72, 41], ⟨16, true, (397893/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [27, 12, 95, 14, 5, 39, 61], ⟨267, true, (223691/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 7,9, true⟩, [28, 13, 96, 15, 24, 22, 89], ⟨679, true, (65751/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [31, 92, 94, 24, 106, 105, 33], ⟨37, true, (181929/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [32, 93, 95, 25, 76, 45], ⟨17, true, (86519/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [33, 94, 96, 26, 44, 42], ⟨127, true, (197641/1000000)⟩⟩]
def state60 : List Endpoint := [⟨127, true, (197641/1000000)⟩, ⟨17, true, (86519/500000)⟩, ⟨37, true, (181929/500000)⟩, ⟨679, true, (65751/500000)⟩, ⟨267, true, (223691/1000000)⟩, ⟨16, true, (397893/1000000)⟩, ⟨567, true, (87561/500000)⟩, ⟨368, true, (53889/500000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [34, 95, 97, 27, 32, 35], ⟨347, false, (91203/200000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 6, 2,1, true⟩, [82, 91, 16, 17, 46, 66, 43], ⟨126, true, (37587/100000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 6, 3,7, true⟩, [83, 92, 17, 18, 43, 11, 30], ⟨367, true, (170297/1000000)⟩⟩, ⟨.polynomial 0, [14, 107, 105], ⟨29, true, (111241/250000)⟩⟩, ⟨.polynomial 53, [6, 108, 32], ⟨39, true, (588853/1000000)⟩⟩, ⟨.polynomial 54, [112, 10, 103], ⟨14, true, (583893/1000000)⟩⟩, ⟨.polynomial 104, [57, 110, 32], ⟨49, true, (188549/250000)⟩⟩, ⟨.polynomial 55, [113, 8, 102], ⟨15, true, (179519/500000)⟩⟩]
def state61 : List Endpoint := [⟨15, true, (179519/500000)⟩, ⟨49, true, (188549/250000)⟩, ⟨14, true, (583893/1000000)⟩, ⟨39, true, (588853/1000000)⟩, ⟨29, true, (111241/250000)⟩, ⟨367, true, (170297/1000000)⟩, ⟨126, true, (37587/100000)⟩, ⟨347, false, (91203/200000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨15, true, (179519/500000)⟩, ⟨49, true, (188549/250000)⟩, ⟨14, true, (583893/1000000)⟩, ⟨39, true, (588853/1000000)⟩, ⟨29, true, (111241/250000)⟩, ⟨367, true, (170297/1000000)⟩, ⟨126, true, (37587/100000)⟩, ⟨347, false, (91203/200000)⟩, ⟨127, true, (197641/1000000)⟩, ⟨37, true, (181929/500000)⟩, ⟨679, true, (65751/500000)⟩, ⟨267, true, (223691/1000000)⟩, ⟨16, true, (397893/1000000)⟩, ⟨567, true, (87561/500000)⟩, ⟨368, true, (53889/500000)⟩, ⟨789, false, (69027/250000)⟩, ⟨236, true, (15003/125000)⟩, ⟨679, false, (5517/31250)⟩, ⟨469, true, (34959/200000)⟩, ⟨468, true, (106231/1000000)⟩, ⟨456, true, (145489/1000000)⟩, ⟨136, false, (186297/500000)⟩, ⟨346, true, (118389/1000000)⟩, ⟨269, false, (739/1600)⟩, ⟨69, false, (567909/1000000)⟩, ⟨67, false, (163907/500000)⟩, ⟨56, false, (105847/250000)⟩, ⟨789, true, (91091/500000)⟩, ⟨678, true, (13039/100000)⟩, ⟨479, true, (219517/1000000)⟩, ⟨379, true, (26399/200000)⟩, ⟨357, true, (4039/15625)⟩, ⟨78, false, (556659/1000000)⟩, ⟨47, false, (256907/500000)⟩, ⟨135, false, (647353/1000000)⟩, ⟨145, false, (494599/1000000)⟩, ⟨134, false, (297183/500000)⟩, ⟨13, true, (177263/500000)⟩, ⟨239, false, (140039/250000)⟩, ⟨26, true, (41581/200000)⟩, ⟨479, false, (151549/500000)⟩, ⟨47, true, (441679/1000000)⟩, ⟨19, true, (58981/500000)⟩, ⟨39, false, (765199/1000000)⟩, ⟨378, false, (331521/1000000)⟩, ⟨78, true, (95143/250000)⟩, ⟨137, true, (103241/500000)⟩, ⟨34, false, (111849/250000)⟩, ⟨246, true, (59683/500000)⟩, ⟨138, false, (419463/1000000)⟩, ⟨289, true, (438937/1000000)⟩, ⟨257, true, (220601/1000000)⟩, ⟨67, true, (255679/1000000)⟩, ⟨369, true, (178459/1000000)⟩, ⟨136, true, (294751/1000000)⟩, ⟨48, true, (270153/1000000)⟩, ⟨234, true, (120083/1000000)⟩, ⟨389, true, (49189/250000)⟩, ⟨38, true, (105593/1000000)⟩, ⟨27, false, (360817/1000000)⟩, ⟨149, false, (27055378927/50000000000)⟩, ⟨89, false, (218733/250000)⟩, ⟨49, false, (418888077819/500000000000)⟩, ⟨45, false, (69/100)⟩, ⟨29, false, (273408197/500000000)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (53091/100000)⟩, ⟨34, true, (14206378709/50000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 41, 42, 43, 44, 45, 46, 56, 59, 60, 62, 64, 65, 66, 69, 70, 71, 72, 74, 75, 76, 77, 78, 80, 81, 82, 88, 90, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.polynomial 56, [52, 78, 10], ⟨69, true, (480181/1000000)⟩⟩, ⟨.polynomial 57, [46, 79, 28], ⟨89, true, (327877/500000)⟩⟩, ⟨.polynomial 134, [50, 8, 75], ⟨124, true, (147059/250000)⟩⟩, ⟨.polynomial 58, [51, 14, 74], ⟨247, true, (436057/1000000)⟩⟩, ⟨.polynomial 60, [55, 12, 74], ⟨125, true, (255621/500000)⟩⟩, ⟨.polynomial 106, [27, 79, 25], ⟨345, true, (178439/500000)⟩⟩, ⟨.polynomial 107, [28, 60, 79], ⟨134, true, (25307/50000)⟩⟩, ⟨.polynomial 61, [29, 12, 78], ⟨347, true, (190843/500000)⟩⟩]
def state62 : List Endpoint := [⟨347, true, (190843/500000)⟩, ⟨134, true, (25307/50000)⟩, ⟨345, true, (178439/500000)⟩, ⟨125, true, (255621/500000)⟩, ⟨247, true, (436057/1000000)⟩, ⟨124, true, (147059/250000)⟩, ⟨89, true, (327877/500000)⟩, ⟨69, true, (480181/1000000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 62, [30, 61, 26], ⟨349, true, (471643/1000000)⟩⟩, ⟨.polynomial 135, [40, 55, 79], ⟨135, true, (278989/500000)⟩⟩, ⟨.polynomial 108, [56, 40, 76], ⟨139, true, (431477/1000000)⟩⟩, ⟨.polynomial 1, [83, 40, 77], ⟨149, true, (405517/1000000)⟩⟩, ⟨.polynomial 64, [83, 31, 40], ⟨478, true, (329621/1000000)⟩⟩, ⟨.polynomial 65, [32, 31, 78], ⟨489, true, (187013/500000)⟩⟩, ⟨.polynomial 66, [84, 27, 81], ⟨156, true, (180561/500000)⟩⟩, ⟨.polynomial 162, [99, 13, 19, 73, 58], ⟨28, true, (1411/10000)⟩⟩]
def state63 : List Endpoint := [⟨28, true, (1411/10000)⟩, ⟨156, true, (180561/500000)⟩, ⟨489, true, (187013/500000)⟩, ⟨478, true, (329621/1000000)⟩, ⟨149, true, (405517/1000000)⟩, ⟨139, true, (431477/1000000)⟩, ⟨135, true, (278989/500000)⟩, ⟨349, true, (471643/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 163, [0, 17, 20, 71, 77], ⟨24, true, (12951/50000)⟩⟩, ⟨.polynomial 4, [101, 67, 21, 94, 55], ⟨28, true, (146749/1000000)⟩⟩, ⟨.polynomial 136, [102, 11, 55, 74, 65], ⟨123, true, (200367/1000000)⟩⟩, ⟨.polynomial 164, [103, 11, 28, 75, 66], ⟨237, true, (177001/1000000)⟩⟩, ⟨.polynomial 71, [104, 77, 23, 97, 58], ⟨38, true, (13043/100000)⟩⟩, ⟨.polynomial 110, [58, 96, 0, 14, 68], ⟨138, true, (177/800)⟩⟩, ⟨.polynomial 137, [31, 97, 1, 14, 69], ⟨378, true, (46727/250000)⟩⟩, ⟨.polynomial 72, [2, 14, 26, 98, 70], ⟨389, true, (259903/1000000)⟩⟩]
def state64 : List Endpoint := [⟨389, true, (259903/1000000)⟩, ⟨378, true, (46727/250000)⟩, ⟨138, true, (177/800)⟩, ⟨38, true, (13043/100000)⟩, ⟨237, true, (177001/1000000)⟩, ⟨123, true, (200367/1000000)⟩, ⟨28, true, (146749/1000000)⟩, ⟨24, true, (12951/50000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 138, [5, 99, 101, 17, 73], ⟨234, true, (156641/1000000)⟩⟩, ⟨.polynomial 165, [0, 14, 6, 16, 61], ⟨239, true, (68177/250000)⟩⟩, ⟨.polynomial 166, [6, 101, 103, 18, 70], ⟨234, true, (6269/40000)⟩⟩, ⟨.polynomial 74, [10, 98, 108, 23, 60], ⟨246, true, (7863/62500)⟩⟩, ⟨.polynomial 75, [111, 99, 109, 20, 61], ⟨346, true, (120511/1000000)⟩⟩, ⟨.polynomial 76, [112, 16, 70, 104, 36], ⟨48, true, (73863/250000)⟩⟩, ⟨.polynomial 140, [32, 17, 0, 102, 63], ⟨148, true, (214027/500000)⟩⟩, ⟨.polynomial 112, [112, 18, 1, 102, 64], ⟨468, true, (113137/1000000)⟩⟩]
def state65 : List Endpoint := [⟨468, true, (113137/1000000)⟩, ⟨148, true, (214027/500000)⟩, ⟨48, true, (73863/250000)⟩, ⟨346, true, (120511/1000000)⟩, ⟨246, true, (7863/62500)⟩, ⟨234, true, (6269/40000)⟩, ⟨239, true, (68177/250000)⟩, ⟨234, true, (156641/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨468, true, (113137/1000000)⟩, ⟨148, true, (214027/500000)⟩, ⟨48, true, (73863/250000)⟩, ⟨346, true, (120511/1000000)⟩, ⟨246, true, (7863/62500)⟩, ⟨234, true, (6269/40000)⟩, ⟨239, true, (68177/250000)⟩, ⟨389, true, (259903/1000000)⟩, ⟨378, true, (46727/250000)⟩, ⟨138, true, (177/800)⟩, ⟨38, true, (13043/100000)⟩, ⟨237, true, (177001/1000000)⟩, ⟨123, true, (200367/1000000)⟩, ⟨28, true, (146749/1000000)⟩, ⟨24, true, (12951/50000)⟩, ⟨156, true, (180561/500000)⟩, ⟨489, true, (187013/500000)⟩, ⟨478, true, (329621/1000000)⟩, ⟨149, true, (405517/1000000)⟩, ⟨135, true, (278989/500000)⟩, ⟨349, true, (471643/1000000)⟩, ⟨347, true, (190843/500000)⟩, ⟨134, true, (25307/50000)⟩, ⟨345, true, (178439/500000)⟩, ⟨125, true, (255621/500000)⟩, ⟨247, true, (436057/1000000)⟩, ⟨124, true, (147059/250000)⟩, ⟨69, true, (480181/1000000)⟩, ⟨15, true, (179519/500000)⟩, ⟨49, true, (188549/250000)⟩, ⟨14, true, (583893/1000000)⟩, ⟨39, true, (588853/1000000)⟩, ⟨29, true, (111241/250000)⟩, ⟨126, true, (37587/100000)⟩, ⟨347, false, (91203/200000)⟩, ⟨37, true, (181929/500000)⟩, ⟨16, true, (397893/1000000)⟩, ⟨567, true, (87561/500000)⟩, ⟨368, true, (53889/500000)⟩, ⟨789, false, (69027/250000)⟩, ⟨236, true, (15003/125000)⟩, ⟨679, false, (5517/31250)⟩, ⟨136, false, (186297/500000)⟩, ⟨269, false, (739/1600)⟩, ⟨69, false, (567909/1000000)⟩, ⟨67, false, (163907/500000)⟩, ⟨56, false, (105847/250000)⟩, ⟨678, true, (13039/100000)⟩, ⟨479, true, (219517/1000000)⟩, ⟨78, false, (556659/1000000)⟩, ⟨47, false, (256907/500000)⟩, ⟨135, false, (647353/1000000)⟩, ⟨145, false, (494599/1000000)⟩, ⟨134, false, (297183/500000)⟩, ⟨13, true, (177263/500000)⟩, ⟨26, true, (41581/200000)⟩, ⟨479, false, (151549/500000)⟩, ⟨47, true, (441679/1000000)⟩, ⟨19, true, (58981/500000)⟩, ⟨27, false, (360817/1000000)⟩, ⟨149, false, (27055378927/50000000000)⟩, ⟨89, false, (218733/250000)⟩, ⟨49, false, (418888077819/500000000000)⟩, ⟨45, false, (69/100)⟩, ⟨29, false, (273408197/500000000)⟩, ⟨689, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (53091/100000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked66 : references state65 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 33, 34, 35, 36, 38, 39, 41, 44, 45, 46, 47, 48, 49, 53, 55, 56, 57, 58, 60, 61, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 116] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.polynomial 113, [80, 48, 29, 70, 50], ⟨469, true, (176241/1000000)⟩⟩, ⟨.polynomial 167, [6, 2, 27, 75, 54], ⟨248, true, (204911/1000000)⟩⟩, ⟨.polynomial 168, [7, 20, 28, 22, 55], ⟨249, true, (573707/1000000)⟩⟩, ⟨.polynomial 9, [84, 18, 31, 76, 54], ⟨56, true, (69549/200000)⟩⟩, ⟨.polynomial 9, [50, 55, 32, 77, 19], ⟨35, false, (666509/1000000)⟩⟩, ⟨.polynomial 115, [59, 6, 35, 14, 58], ⟨18, true, (118169/250000)⟩⟩, ⟨.polynomial 79, [36, 75, 34, 77, 58], ⟨17, true, (1773/10000)⟩⟩, ⟨.polynomial 80, [87, 44, 3, 77, 52], ⟨456, true, (9271/62500)⟩⟩]
def state66 : List Endpoint := [⟨456, true, (9271/62500)⟩, ⟨17, true, (1773/10000)⟩, ⟨18, true, (118169/250000)⟩, ⟨35, false, (666509/1000000)⟩, ⟨56, true, (69549/200000)⟩, ⟨249, true, (573707/1000000)⟩, ⟨248, true, (204911/1000000)⟩, ⟨469, true, (176241/1000000)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 118, [48, 23, 41, 81, 50], ⟨256, true, (105073/500000)⟩⟩, ⟨.polynomial 169, [44, 84, 86, 20, 68], ⟨379, true, (27881/200000)⟩⟩, ⟨.polynomial 12, [67, 85, 87, 35, 66], ⟨27, true, (269317/1000000)⟩⟩, ⟨.polynomial 12, [68, 86, 88, 36, 70], ⟨479, true, (45247/200000)⟩⟩, ⟨.polynomial 141, [47, 29, 69, 20, 46], ⟨78, true, (444039/1000000)⟩⟩, ⟨.polynomial 170, [6, 60, 0, 79, 58], ⟨178, true, (98247/500000)⟩⟩, ⟨.polynomial 171, [22, 2, 4, 31, 48], ⟨789, true, (193493/1000000)⟩⟩, ⟨.polynomial 81, [46, 90, 92, 21, 79], ⟨379, true, (14653/100000)⟩⟩]
def state67 : List Endpoint := [⟨379, true, (14653/100000)⟩, ⟨789, true, (193493/1000000)⟩, ⟨178, true, (98247/500000)⟩, ⟨78, true, (444039/1000000)⟩, ⟨479, true, (45247/200000)⟩, ⟨27, true, (269317/1000000)⟩, ⟨379, true, (27881/200000)⟩, ⟨256, true, (105073/500000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 172, [77, 59, 48, 81, 43], ⟨289, false, (377699/500000)⟩⟩, ⟨.polynomial 173, [48, 33, 46, 24, 78], ⟨349, true, (475767/1000000)⟩⟩, ⟨.polynomial 174, [16, 49, 34, 100, 15, 28, 1], ⟨34, true, (304839/1000000)⟩⟩, ⟨.polynomial 119, [43, 99, 34, 33, 10, 49, 82], ⟨126, true, (191149/500000)⟩⟩, ⟨.polynomial 17, [62, 83, 39, 100, 93, 50, 35], ⟨34, false, (417853/1000000)⟩⟩, ⟨.polynomial 17, [40, 101, 36, 2, 94, 51, 84], ⟨136, true, (156723/500000)⟩⟩, ⟨.polynomial 17, [41, 102, 37, 3, 95, 52, 64], ⟨45, true, (116093/200000)⟩⟩, ⟨.polynomial 144, [89, 25, 70, 53, 9, 103, 73], ⟨168, true, (47443/200000)⟩⟩]
def state68 : List Endpoint := [⟨168, true, (47443/200000)⟩, ⟨45, true, (116093/200000)⟩, ⟨136, true, (156723/500000)⟩, ⟨34, false, (417853/1000000)⟩, ⟨126, true, (191149/500000)⟩, ⟨34, true, (304839/1000000)⟩, ⟨349, true, (475767/1000000)⟩, ⟨289, false, (377699/500000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def kept69 : List Endpoint := [⟨168, true, (47443/200000)⟩, ⟨45, true, (116093/200000)⟩, ⟨136, true, (156723/500000)⟩, ⟨34, false, (417853/1000000)⟩, ⟨126, true, (191149/500000)⟩, ⟨349, true, (475767/1000000)⟩, ⟨289, false, (377699/500000)⟩, ⟨379, true, (14653/100000)⟩, ⟨789, true, (193493/1000000)⟩, ⟨479, true, (45247/200000)⟩, ⟨27, true, (269317/1000000)⟩, ⟨456, true, (9271/62500)⟩, ⟨17, true, (1773/10000)⟩, ⟨18, true, (118169/250000)⟩, ⟨35, false, (666509/1000000)⟩, ⟨248, true, (204911/1000000)⟩, ⟨469, true, (176241/1000000)⟩, ⟨468, true, (113137/1000000)⟩, ⟨148, true, (214027/500000)⟩, ⟨346, true, (120511/1000000)⟩, ⟨246, true, (7863/62500)⟩, ⟨234, true, (6269/40000)⟩, ⟨239, true, (68177/250000)⟩, ⟨389, true, (259903/1000000)⟩, ⟨378, true, (46727/250000)⟩, ⟨138, true, (177/800)⟩, ⟨38, true, (13043/100000)⟩, ⟨123, true, (200367/1000000)⟩, ⟨28, true, (146749/1000000)⟩, ⟨156, true, (180561/500000)⟩, ⟨347, true, (190843/500000)⟩, ⟨134, true, (25307/50000)⟩, ⟨345, true, (178439/500000)⟩, ⟨15, true, (179519/500000)⟩, ⟨49, true, (188549/250000)⟩, ⟨14, true, (583893/1000000)⟩, ⟨39, true, (588853/1000000)⟩, ⟨29, true, (111241/250000)⟩, ⟨37, true, (181929/500000)⟩, ⟨16, true, (397893/1000000)⟩, ⟨368, true, (53889/500000)⟩, ⟨789, false, (69027/250000)⟩, ⟨679, false, (5517/31250)⟩, ⟨269, false, (739/1600)⟩, ⟨69, false, (567909/1000000)⟩, ⟨56, false, (105847/250000)⟩, ⟨78, false, (556659/1000000)⟩, ⟨135, false, (647353/1000000)⟩, ⟨134, false, (297183/500000)⟩, ⟨13, true, (177263/500000)⟩, ⟨26, true, (41581/200000)⟩, ⟨47, true, (441679/1000000)⟩, ⟨19, true, (58981/500000)⟩, ⟨27, false, (360817/1000000)⟩, ⟨149, false, (27055378927/50000000000)⟩, ⟨89, false, (218733/250000)⟩, ⟨49, false, (418888077819/500000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked69 : references state68 [0, 1, 2, 3, 4, 6, 7, 8, 9, 12, 13, 16, 17, 18, 19, 22, 23, 24, 25, 27, 28, 29, 30, 31, 32, 33, 34, 36, 37, 39, 45, 46, 47, 52, 53, 54, 55, 56, 59, 60, 62, 63, 65, 67, 68, 70, 73, 75, 77, 78, 79, 81, 82, 83, 84, 85, 86, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106] = some kept69 := by decide +kernel

def steps69 : List Step := [⟨.polynomial 145, [29, 38, 2, 71, 65, 12, 47], ⟨67, true, (273477/1000000)⟩⟩, ⟨.polynomial 175, [41, 70, 58, 39, 24, 0, 47], ⟨369, true, (206481/1000000)⟩⟩, ⟨.polynomial 176, [31, 38, 4, 72, 67, 54, 49], ⟨69, true, (19221/40000)⟩⟩, ⟨.polynomial 177, [75, 25, 19, 76, 0, 24, 59], ⟨236, true, (13973/100000)⟩⟩, ⟨.polynomial 178, [22, 0, 29, 24, 70, 8, 52], ⟨268, true, (2591/12500)⟩⟩, ⟨.polynomial 83, [36, 33, 40, 73, 54, 20, 8], ⟨128, true, (240783/500000)⟩⟩, ⟨.polynomial 179, [36, 34, 57, 74, 44, 21, 9], ⟨278, true, (205391/500000)⟩⟩, ⟨.polynomial 84, [12, 35, 41, 75, 43, 22, 13], ⟨34, true, (345011/1000000)⟩⟩]
def state69 : List Endpoint := [⟨34, true, (345011/1000000)⟩, ⟨278, true, (205391/500000)⟩, ⟨128, true, (240783/500000)⟩, ⟨268, true, (2591/12500)⟩, ⟨236, true, (13973/100000)⟩, ⟨69, true, (19221/40000)⟩, ⟨369, true, (206481/1000000)⟩, ⟨67, true, (273477/1000000)⟩] ++ kept69
theorem checked69 : replayWithCorners facts clauses kept69 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 84, [13, 36, 42, 76, 44, 23, 11], ⟨289, true, (311857/500000)⟩⟩, ⟨.polynomial 180, [7, 37, 6, 77, 45, 4, 15], ⟨36, true, (65213/250000)⟩⟩, ⟨.polynomial 181, [49, 76, 10, 2, 23, 29, 58], ⟨68, true, (295791/1000000)⟩⟩, ⟨.polynomial 182, [15, 77, 11, 32, 5, 30, 59], ⟨268, true, (220007/1000000)⟩⟩, ⟨.polynomial 183, [1, 19, 69, 50, 9, 36, 67], ⟨367, true, (95433/500000)⟩⟩, ⟨.polynomial 184, [85, 36, 29, 39, 10, 79, 69], ⟨368, true, (109631/1000000)⟩⟩, ⟨.polynomial 185, [24, 32, 7, 49, 42, 77, 60], ⟨124, true, (165623/250000)⟩⟩, ⟨.polynomial 29, [82, 50, 84, 0, 52, 78, 69], ⟨27, true, (290691/1000000)⟩⟩]
def state70 : List Endpoint := [⟨27, true, (290691/1000000)⟩, ⟨124, true, (165623/250000)⟩, ⟨368, true, (109631/1000000)⟩, ⟨367, true, (95433/500000)⟩, ⟨268, true, (220007/1000000)⟩, ⟨68, true, (295791/1000000)⟩, ⟨36, true, (65213/250000)⟩, ⟨289, true, (311857/500000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 29, [83, 51, 85, 1, 53, 79, 69], ⟨149, true, (217971/500000)⟩⟩, ⟨.polynomial 147, [45, 0, 8, 52, 54, 35, 72], ⟨124, true, (353527/500000)⟩⟩, ⟨.polynomial 149, [44, 1, 41, 53, 54, 36, 66], ⟨89, true, (775071/1000000)⟩⟩, ⟨.polynomial 149, [45, 2, 42, 54, 55, 37, 74], ⟨134, true, (8227/15625)⟩⟩, ⟨.polynomial 149, [75, 68, 46, 3, 43, 55, 56], ⟨148, false, (10577/20000)⟩⟩, ⟨.polynomial 86, [64, 69, 17, 4, 43, 85, 3], ⟨369, false, (133121/500000)⟩⟩, ⟨.polynomial 186, [10, 5, 79, 4, 13, 86, 1], ⟨269, true, (25961/62500)⟩⟩, ⟨.polynomial 187, [9, 6, 80, 3, 46, 87, 2], ⟨369, true, (228667/1000000)⟩⟩]
def state71 : List Endpoint := [⟨369, true, (228667/1000000)⟩, ⟨269, true, (25961/62500)⟩, ⟨369, false, (133121/500000)⟩, ⟨148, false, (10577/20000)⟩, ⟨134, true, (8227/15625)⟩, ⟨89, true, (775071/1000000)⟩, ⟨124, true, (353527/500000)⟩, ⟨149, true, (217971/500000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def kept72 : List Endpoint := [⟨369, true, (228667/1000000)⟩, ⟨269, true, (25961/62500)⟩, ⟨369, false, (133121/500000)⟩, ⟨89, true, (775071/1000000)⟩, ⟨124, true, (353527/500000)⟩, ⟨27, true, (290691/1000000)⟩, ⟨367, true, (95433/500000)⟩, ⟨268, true, (220007/1000000)⟩, ⟨36, true, (65213/250000)⟩, ⟨289, true, (311857/500000)⟩, ⟨34, true, (345011/1000000)⟩, ⟨278, true, (205391/500000)⟩, ⟨168, true, (47443/200000)⟩, ⟨45, true, (116093/200000)⟩, ⟨379, true, (14653/100000)⟩, ⟨789, true, (193493/1000000)⟩, ⟨479, true, (45247/200000)⟩, ⟨456, true, (9271/62500)⟩, ⟨35, false, (666509/1000000)⟩, ⟨468, true, (113137/1000000)⟩, ⟨234, true, (6269/40000)⟩, ⟨389, true, (259903/1000000)⟩, ⟨378, true, (46727/250000)⟩, ⟨38, true, (13043/100000)⟩, ⟨123, true, (200367/1000000)⟩, ⟨28, true, (146749/1000000)⟩, ⟨156, true, (180561/500000)⟩, ⟨345, true, (178439/500000)⟩, ⟨15, true, (179519/500000)⟩, ⟨14, true, (583893/1000000)⟩, ⟨39, true, (588853/1000000)⟩, ⟨29, true, (111241/250000)⟩, ⟨16, true, (397893/1000000)⟩, ⟨789, false, (69027/250000)⟩, ⟨679, false, (5517/31250)⟩, ⟨269, false, (739/1600)⟩, ⟨69, false, (567909/1000000)⟩, ⟨56, false, (105847/250000)⟩, ⟨78, false, (556659/1000000)⟩, ⟨135, false, (647353/1000000)⟩, ⟨134, false, (297183/500000)⟩, ⟨13, true, (177263/500000)⟩, ⟨26, true, (41581/200000)⟩, ⟨27, false, (360817/1000000)⟩, ⟨689, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked72 : references state71 [0, 1, 2, 5, 6, 8, 11, 12, 14, 15, 16, 17, 24, 25, 31, 32, 33, 35, 38, 41, 45, 47, 48, 50, 51, 52, 53, 56, 57, 59, 60, 61, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 77, 81, 82, 83, 84, 85, 86, 89, 90, 91, 92, 93, 96, 97] = some kept72 := by decide +kernel

def steps72 : List Step := [⟨.polynomial 188, [15, 55, 3, 49, 54, 19, 38], ⟨469, true, (180717/1000000)⟩⟩, ⟨.polynomial 189, [43, 48, 2, 29, 32, 27, 37], ⟨125, true, (115919/200000)⟩⟩, ⟨.polynomial 190, [10, 49, 2, 30, 32, 28, 41], ⟨69, true, (492787/1000000)⟩⟩, ⟨.polynomial 151, [10, 50, 47, 1, 12, 29, 38], ⟨158, true, (648659/1000000)⟩⟩, ⟨.polynomial 152, [38, 43, 10, 51, 4, 52, 30], ⟨379, false, (208433/1000000)⟩⟩, ⟨.polynomial 191, [27, 52, 26, 53, 19, 1, 44], ⟨789, true, (42203/200000)⟩⟩, ⟨.polynomial 88, [46, 43, 35, 56, 47, 23, 32], ⟨34, false, (100213/250000)⟩⟩, ⟨.polynomial 192, [12, 19, 18, 39, 32, 52, 45], ⟨126, true, (221007/500000)⟩⟩]
def state72 : List Endpoint := [⟨126, true, (221007/500000)⟩, ⟨34, false, (100213/250000)⟩, ⟨789, true, (42203/200000)⟩, ⟨379, false, (208433/1000000)⟩, ⟨158, true, (648659/1000000)⟩, ⟨69, true, (492787/1000000)⟩, ⟨125, true, (115919/200000)⟩, ⟨469, true, (180717/1000000)⟩] ++ kept72
theorem checked72 : replayWithCorners facts clauses kept72 steps72 = some state72 := by
  decide +kernel

def kept73 : List Endpoint := [⟨126, true, (221007/500000)⟩, ⟨34, false, (100213/250000)⟩, ⟨789, true, (42203/200000)⟩, ⟨379, false, (208433/1000000)⟩, ⟨69, true, (492787/1000000)⟩, ⟨469, true, (180717/1000000)⟩, ⟨369, true, (228667/1000000)⟩, ⟨369, false, (133121/500000)⟩, ⟨124, true, (353527/500000)⟩, ⟨34, true, (345011/1000000)⟩, ⟨45, true, (116093/200000)⟩, ⟨479, true, (45247/200000)⟩, ⟨35, false, (666509/1000000)⟩, ⟨234, true, (6269/40000)⟩, ⟨38, true, (13043/100000)⟩, ⟨123, true, (200367/1000000)⟩, ⟨345, true, (178439/500000)⟩, ⟨14, true, (583893/1000000)⟩, ⟨29, true, (111241/250000)⟩, ⟨16, true, (397893/1000000)⟩, ⟨789, false, (69027/250000)⟩, ⟨269, false, (739/1600)⟩, ⟨134, false, (297183/500000)⟩, ⟨13, true, (177263/500000)⟩, ⟨27, false, (360817/1000000)⟩, ⟨689, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked73 : references state72 [0, 1, 2, 3, 5, 7, 8, 10, 12, 18, 21, 24, 26, 28, 31, 32, 35, 37, 39, 40, 41, 43, 48, 49, 51, 52, 53, 54, 59, 60, 61, 62, 64] = some kept73 := by decide +kernel

def steps73 : List Step := [⟨.polynomial 193, [29, 19, 31, 0, 18, 26, 24], ⟨169, true, (331173/1000000)⟩⟩, ⟨.polynomial 194, [2, 22, 33, 6, 14, 5, 7], ⟨24, false, (398417/1000000)⟩⟩, ⟨.polynomial 195, [11, 1, 19, 8, 25, 7, 24], ⟨69, true, (524667/1000000)⟩⟩, ⟨.polynomial 196, [12, 28, 31, 0, 17, 8, 10], ⟨48, true, (78463/200000)⟩⟩, ⟨.polynomial 197, [17, 3, 12, 10, 19, 9, 26], ⟨269, true, (420267/1000000)⟩⟩, ⟨.polynomial 197, [27, 26, 18, 4, 20, 10, 13], ⟨369, false, (65911/250000)⟩⟩, ⟨.polynomial 198, [19, 31, 34, 1, 36, 11, 0], ⟨248, true, (3341/12500)⟩⟩, ⟨.polynomial 199, [39, 18, 20, 38, 16, 36, 5], ⟨379, true, (6797/40000)⟩⟩]
def state73 : List Endpoint := [⟨379, true, (6797/40000)⟩, ⟨248, true, (3341/12500)⟩, ⟨369, false, (65911/250000)⟩, ⟨269, true, (420267/1000000)⟩, ⟨48, true, (78463/200000)⟩, ⟨69, true, (524667/1000000)⟩, ⟨24, false, (398417/1000000)⟩, ⟨169, true, (331173/1000000)⟩] ++ kept73
theorem checked73 : replayWithCorners facts clauses kept73 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 156, [40, 10, 38, 39, 22, 37, 11], ⟨28, true, (193843/1000000)⟩⟩, ⟨.polynomial 200, [7, 29, 2, 40, 5, 38, 0], ⟨479, false, (31381/125000)⟩⟩, ⟨.polynomial 201, [22, 0, 26, 41, 20, 2, 37], ⟨34, false, (381727/1000000)⟩⟩, ⟨.polynomial 201, [20, 38, 27, 42, 21, 3, 23], ⟨479, true, (61481/250000)⟩⟩, ⟨.polynomial 202, [40, 43, 8, 4, 26, 0, 32], ⟨34, true, (194469/500000)⟩⟩]
def state74 : List Endpoint := [⟨34, true, (194469/500000)⟩, ⟨479, true, (61481/250000)⟩, ⟨34, false, (381727/1000000)⟩, ⟨479, false, (31381/125000)⟩, ⟨28, true, (193843/1000000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 6)
    (hbox : BoundsRmmppp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6))) : False := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hAEP hAQS hBFP hBQS hCFP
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
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hkept15 := retain_endpoints hstate14 retainChecked15
  have hstate15 := replayWithCorners_sound hs hx hr hkept15 checked15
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
  have hkept36 := retain_endpoints hstate35 retainChecked36
  have hstate36 := replayWithCorners_sound hs hx hr hkept36 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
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
  have hkept69 := retain_endpoints hstate68 retainChecked69
  have hstate69 := replayWithCorners_sound hs hx hr hkept69 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hkept72 := retain_endpoints hstate71 retainChecked72
  have hstate72 := replayWithCorners_sound hs hx hr hkept72 checked72
  have hkept73 := retain_endpoints hstate72 retainChecked73
  have hstate73 := replayWithCorners_sound hs hx hr hkept73 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  exact false_of_endpoints (index := areaIndex (0,3,4))
    (l := 0) (u := 2) (low := (194469/500000)) (high := (381727/1000000))
    hstate74 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 6)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6))) : False := by
  have hbox := BoundsRmmppp.bounds_hold p hc  hEHQ hAFP hAFQ hAEP hAQS
  exact Stage0.excluded p hc hbox hEHQ hAFP hAFQ hAEP hAQS hBFP hBQS hCFP

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_SH.Rmmpppmmm
