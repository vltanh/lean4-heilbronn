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

/-! The scalar contradiction of the RE/SH route Rmmpppmpm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_SH.Rmmpppmpm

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

def facts : List SFact := [Bracket.fact (4,1,6) true, Bracket.fact (8,9,6) false, Bracket.fact (8,9,7) true, Bracket.fact (6,9,3) true, Bracket.fact (6,9,2) true, Bracket.fact (6,2,8) true, Bracket.fact (6,0,8) true, Bracket.fact (2,7,5) false, Bracket.fact (2,6,4) false, Bracket.fact (5,7,8) true, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (2,5,6) false, Bracket.fact (2,7,9) true, Bracket.fact (3,5,6) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 6)
    (hbox : BoundsRmmppp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) true :: Bracket.fact (0,7,9) true :: Bracket.fact (2,5,6) false :: Bracket.fact (2,7,9) true :: Bracket.fact (3,5,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) true hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) false hCFP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb17 := (Bracket.fact (6,9,3) true) :: (Bracket.fact (6,9,2) true) :: (Bracket.fact (6,2,8) true) :: (Bracket.fact (6,0,8) true) :: (Bracket.fact (2,7,5) false) :: (Bracket.fact (2,6,4) false) :: tb11
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .hull 5, .central false, .hull 4, false, false⟩, ⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨3, .hull 5, .central false, .hull 4, false, true⟩, ⟨3, .hull 6, .central false, .hull 4, false, true⟩, ⟨1, .hull 5, .central false, .hull 4, false, true⟩, ⟨2, .hull 4, .central false, .hull 3, false, true⟩]) ht11 (by rfl)
  have hf17 : SFact.Holds W (Bracket.fact (8,9,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 6) (V 3) (V 4) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 4 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 3 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hnear hfar
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 9 8 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,7)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (4,9,7)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (8,9,7) true
    change 0 < sarea (W 8) (W 9) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb18 := (Bracket.fact (8,9,7) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (8,9,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 3) (V 6) (V 7) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 7 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 3) (j := 6) (k := 7) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.2.2.2.2.2.2.2
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 8 9 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,6)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (1,8,6)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (8,9,6) false
    exact h
  let tb19 := (Bracket.fact (8,9,6) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    have hout : ¬ InTriangle (W 6) (V 7) (V 4) (V 6) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 7 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 4 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hfar hnear
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 1 4 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,9,6)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (9,1,6)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (4,1,6) true
    change 0 < sarea (W 4) (W 1) (W 6)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb20 := (Bracket.fact (4,1,6) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  exact ht20

def seeds : List Endpoint := [⟨149, false, (27055378927/50000000000)⟩, ⟨458, false, (47347074973/125000000000)⟩, ⟨145, false, (113057984499/200000000000)⟩, ⟨135, false, (867571/1000000)⟩, ⟨349, false, (12589411207/15625000000)⟩, ⟨345, false, (46909/100000)⟩, ⟨289, false, (875981/1000000)⟩, ⟨249, false, (875981/1000000)⟩, ⟨248, false, (30758320853/50000000000)⟩, ⟨245, false, (69/100)⟩, ⟨15, false, (325280997743/500000000000)⟩, ⟨49, false, (418888077819/500000000000)⟩, ⟨14, false, (374933/500000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (393401350097/1000000000000)⟩, ⟨35, false, (867571/1000000)⟩, ⟨34, false, (47254015443/62500000000)⟩, ⟨28, false, (354782865959/1000000000000)⟩, ⟨24, false, (36439862421/62500000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (53091/100000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (86942015501/200000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨289, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (279/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (91819364747/200000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨49, true, (347/500)⟩, ⟨47, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (53091/100000)⟩, ⟨34, true, (14206378709/50000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (43727010897/250000000000)⟩, ⟨24, true, (81111922181/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRmmppp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,9) false (27055378927/50000000000) (by decide) (by decide +kernel) (by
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
    cap_seed hs (3,4,5) true (46909/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((46909/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (875981/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((875981/1000000))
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
    cap_seed hs (2,4,8) false (30758320853/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((30758320853/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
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
    cap_seed hs (0,4,1) true (374933/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((374933/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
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
    cap_seed hs (0,2,8) true (354782865959/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((354782865959/1000000000000))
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
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (91819364747/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-91819364747/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (43727010897/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-43727010897/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,4) true (81111922181/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-81111922181/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,4,1) 6
def clause : Clause := [[(1,[14]), (-1,[46]), (-1,[146]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,4,1,9⟩
def clause : Clause := [[(-1,[24, 19]), (-1,[12, 49]), (1,[29, 14])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,0,3,4,9⟩
def clause : Clause := [[(-1,[23, 249]), (1,[24, 239]), (-1,[29, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,0,3,8,9⟩
def clause : Clause := [[(-1,[34, 489]), (1,[48, 349]), (-1,[49, 348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,0,1,6,9⟩
def clause : Clause := [[(1,[14, 469]), (-1,[46, 149]), (-1,[49, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,2,3,8,9⟩
def clause : Clause := [[(-1,[234, 489]), (1,[248, 349]), (-1,[249, 348])]]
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
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(-1,[134, 157]), (-1,[135, 147]), (1,[137, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨9,0,4,6,7⟩
def clause : Clause := [[(-1,[49, 679]), (1,[69, 479]), (-1,[79, 469])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 0 4 1 6 8 9
def clause : Clause := [[(1,[168, 49]), (-1,[689, 14]), (-1,[189, 46]), (-1,[169, 48])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 3 5 0 4 1 6
def clause : Clause := [[(-1,[14, 356]), (-1,[146, 35]), (1,[16, 345]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 3 5 0 4 6 7
def clause : Clause := [[(-1,[46, 357]), (-1,[467, 35]), (1,[67, 345]), (-1,[47, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 4 1 2 6 7 9
def clause : Clause := [[(1,[267, 149]), (-1,[679, 124]), (-1,[279, 146]), (-1,[269, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 4 1 2 7 8 9
def clause : Clause := [[(1,[278, 149]), (-1,[789, 124]), (-1,[289, 147]), (-1,[279, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 4 9 0 2 5 7
def clause : Clause := [[(-1,[25, 479]), (1,[257, 49]), (-1,[57, 249]), (-1,[27, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 4 9 2 3 5 6
def clause : Clause := [[(-1,[235, 469]), (-1,[356, 249]), (1,[256, 349]), (-1,[236, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(1,[45]), (-1,[56]), (-1,[46]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (0,4,6,7)
def clause : Clause := [[(-1,[46]), (-1,[67]), (1,[47]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (2,7,8,9)
def clause : Clause := [[(-1,[278]), (1,[289]), (-1,[279]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (4,1,6,8)
def clause : Clause := [[(-1,[146]), (-1,[468]), (1,[148]), (-1,[168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.quad (4,5,1,8) [6, 7] true
def clause : Clause := [(rel.index facts true).getD []]
end C30

namespace C31
def rel : Relation := Relation.supportPent (8,7,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C31

namespace C32
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C32

namespace C33
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C33

namespace C34
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C34

namespace C35
def terms : SignedPoly := earSupportTerms (0,7,4,8,3) false (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C35

namespace C36
def rel : Relation := Relation.fan (0,4,7) 6
def clause : Clause := [[(1,[47]), (-1,[46]), (-1,[467]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (0,8,9) 7
def clause : Clause := [[(1,[89]), (-1,[78]), (-1,[789]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (2,6,9) 7
def clause : Clause := [[(1,[269]), (-1,[267]), (-1,[679]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (2,8,9) 7
def clause : Clause := [[(1,[289]), (-1,[278]), (-1,[789]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (4,8,9) 6
def clause : Clause := [[(1,[489]), (-1,[468]), (-1,[689]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.plucker ⟨2,0,3,8,9⟩
def clause : Clause := [[(-1,[23, 289]), (1,[28, 239]), (-1,[29, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.plucker ⟨3,5,1,6,8⟩
def clause : Clause := [[(-1,[135, 368]), (-1,[356, 138]), (1,[358, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.plucker ⟨4,0,2,1,9⟩
def clause : Clause := [[(-1,[24, 149]), (-1,[14, 249]), (1,[49, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.plucker ⟨4,0,3,7,8⟩
def clause : Clause := [[(-1,[34, 478]), (-1,[47, 348]), (1,[48, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.plucker ⟨4,0,6,7,9⟩
def clause : Clause := [[(-1,[46, 479]), (1,[47, 469]), (-1,[49, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨5,0,3,6,9⟩
def clause : Clause := [[(-1,[35, 569]), (1,[56, 359]), (-1,[59, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨1,0,4,5,7⟩
def clause : Clause := [[(-1,[14, 157]), (-1,[15, 147]), (1,[17, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨8,2,3,4,9⟩
def clause : Clause := [[(-1,[238, 489]), (1,[248, 389]), (-1,[289, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.six 0 4 2 7 8 9
def clause : Clause := [[(1,[278, 49]), (-1,[789, 24]), (-1,[289, 47]), (-1,[279, 48])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.six 0 4 3 5 1 6
def clause : Clause := [[(-1,[135, 46]), (-1,[156, 34]), (1,[136, 45]), (-1,[356, 14])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.six 0 4 3 5 6 9
def clause : Clause := [[(-1,[356, 49]), (-1,[569, 34]), (1,[369, 45]), (-1,[359, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.six 4 1 2 3 5 6
def clause : Clause := [[(-1,[235, 146]), (-1,[356, 124]), (1,[256, 134]), (-1,[236, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.six 1 7 0 3 4 5
def clause : Clause := [[(-1,[34, 157]), (-1,[345, 17]), (1,[45, 137]), (-1,[35, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.six 1 7 0 4 8 9
def clause : Clause := [[(-1,[48, 179]), (-1,[489, 17]), (-1,[89, 147]), (1,[49, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.six 6 7 0 4 5 9
def clause : Clause := [[(-1,[45, 679]), (-1,[459, 67]), (-1,[59, 467]), (1,[49, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 6 9 0 3 5 7
def clause : Clause := [[(-1,[35, 679]), (1,[357, 69]), (-1,[57, 369]), (-1,[37, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.supportPent (0,3,8,6,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C65

namespace C66
def terms : SignedPoly := earSupportTerms (0,1,4,8,3) false (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C66

namespace C67
def rel : Relation := Relation.fan (0,4,5) 6
def clause : Clause := [[(1,[45]), (-1,[46]), (-1,[456]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨3,0,5,1,8⟩
def clause : Clause := [[(1,[35, 138]), (-1,[13, 358]), (-1,[38, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨4,0,5,1,6⟩
def clause : Clause := [[(-1,[45, 146]), (1,[14, 456]), (-1,[46, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 1 7 0 3 5 6
def clause : Clause := [[(-1,[35, 167]), (-1,[356, 17]), (1,[56, 137]), (-1,[36, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 7 8 0 3 4 1
def clause : Clause := [[(-1,[34, 178]), (1,[134, 78]), (-1,[14, 378]), (-1,[13, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.affine (3,4,5,6)
def clause : Clause := [[(1,[345]), (-1,[356]), (-1,[346]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨4,0,3,1,8⟩
def clause : Clause := [[(-1,[34, 148]), (-1,[14, 348]), (1,[48, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨4,0,3,6,7⟩
def clause : Clause := [[(-1,[34, 467]), (-1,[46, 347]), (1,[47, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (-1,[279]), (1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨2,3,4,8,9⟩
def clause : Clause := [[(1,[234, 289]), (-1,[238, 249]), (-1,[239, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 7 9 0 4 1 6
def clause : Clause := [[(-1,[14, 679]), (-1,[146, 79]), (1,[16, 479]), (-1,[46, 179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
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
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    quad_cost_clause p.domain hs (4,5,1,8) [6, 7] true (by decide +kernel),
    support_pent_clause p.domain hs (8,7,9,5,4) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C32.terms (by simpa [C32.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C33.terms (by
      have h := p.upper_area.1
      norm_num [C33.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C34.terms (by
      have h := p.upper_area.2
      norm_num [C34.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 0 7 4 8 3 false (66/125) (66/125) (38/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,7,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,7,4) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (7,4,8) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (7,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,3,8,6,7) true (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 0 1 4 8 3 false (66/125) (66/125) (38/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,1,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,1,4) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,4,8) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [12, 65, 38], ⟨16, false, (281933/500000)⟩⟩, ⟨.polynomial 1, [12, 66, 33], ⟨69, false, (651777/1000000)⟩⟩, ⟨.polynomial 2, [76, 61, 74, 65, 14], ⟨29, true, (10619/100000)⟩⟩, ⟨.polynomial 3, [78, 56, 0, 60, 21], ⟨239, true, (127637/1000000)⟩⟩, ⟨.polynomial 4, [79, 47, 72, 59, 18], ⟨235, true, (36873/250000)⟩⟩, ⟨.polynomial 5, [73, 51, 72, 54, 21], ⟨358, true, (99623/1000000)⟩⟩, ⟨.polynomial 6, [75, 36, 69, 52, 10], ⟨48, true, (17849/100000)⟩⟩, ⟨.polynomial 7, [72, 42, 70, 45, 19], ⟨469, true, (120673/1000000)⟩⟩]
def state0 : List Endpoint := [⟨469, true, (120673/1000000)⟩, ⟨48, true, (17849/100000)⟩, ⟨358, true, (99623/1000000)⟩, ⟨235, true, (36873/250000)⟩, ⟨239, true, (127637/1000000)⟩, ⟨29, true, (10619/100000)⟩, ⟨69, false, (651777/1000000)⟩, ⟨16, false, (281933/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [65, 38, 61, 54, 12], ⟨248, true, (112307/1000000)⟩⟩, ⟨.polynomial 9, [77, 38, 71, 53, 12], ⟨56, true, (200641/1000000)⟩⟩, ⟨.polynomial 10, [78, 38, 71, 55, 20], ⟨357, true, (15179/100000)⟩⟩, ⟨.polynomial 11, [59, 39, 56, 48, 13], ⟨137, true, (158861/1000000)⟩⟩, ⟨.polynomial 12, [75, 33, 70, 4, 10], ⟨479, true, (116243/1000000)⟩⟩, ⟨.polynomial 13, [33, 79, 35, 78, 37, 6, 24], ⟨168, true, (15173/125000)⟩⟩, ⟨.polynomial 14, [80, 58, 52, 82, 79, 59, 19], ⟨16, true, (10633/40000)⟩⟩, ⟨.polynomial 15, [80, 4, 49, 83, 79, 59, 20], ⟨67, true, (95331/500000)⟩⟩]
def state1 : List Endpoint := [⟨67, true, (95331/500000)⟩, ⟨16, true, (10633/40000)⟩, ⟨168, true, (15173/125000)⟩, ⟨479, true, (116243/1000000)⟩, ⟨137, true, (158861/1000000)⟩, ⟨357, true, (15179/100000)⟩, ⟨56, true, (200641/1000000)⟩, ⟨248, true, (112307/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [37, 70, 67, 54, 68, 53, 16], ⟨267, true, (3571/25000)⟩⟩, ⟨.polynomial 17, [36, 71, 67, 54, 68, 53, 17], ⟨278, true, (21851/125000)⟩⟩, ⟨.polynomial 18, [91, 5, 79, 71, 89, 57, 29], ⟨257, true, (6977/62500)⟩⟩, ⟨.polynomial 19, [14, 11, 63, 72, 75, 58, 23], ⟨256, true, (3529/31250)⟩⟩, ⟨.polynomial 20, [85, 10, 60], ⟨45, true, (386641/1000000)⟩⟩, ⟨.polynomial 21, [86, 6, 59], ⟨14, true, (18073/40000)⟩⟩, ⟨.polynomial 22, [87, 6, 56], ⟨47, true, (188331/500000)⟩⟩, ⟨.polynomial 23, [34, 81, 10], ⟨47, false, (314267/500000)⟩⟩]
def state2 : List Endpoint := [⟨47, false, (314267/500000)⟩, ⟨47, true, (188331/500000)⟩, ⟨14, true, (18073/40000)⟩, ⟨45, true, (386641/1000000)⟩, ⟨256, true, (3529/31250)⟩, ⟨257, true, (6977/62500)⟩, ⟨278, true, (21851/125000)⟩, ⟨267, true, (3571/25000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [8, 82, 45], ⟨69, true, (188331/500000)⟩⟩, ⟨.polynomial 25, [32, 76, 12], ⟨247, false, (333369/500000)⟩⟩, ⟨.polynomial 26, [7, 77, 52], ⟨259, true, (9301/31250)⟩⟩, ⟨.polynomial 27, [9, 78, 46], ⟨289, true, (45101/125000)⟩⟩, ⟨.polynomial 28, [66, 61, 14], ⟨148, true, (38423/125000)⟩⟩, ⟨.polynomial 29, [66, 16, 52], ⟨149, true, (302243/1000000)⟩⟩, ⟨.polynomial 30, [31], ⟨158, true, (365223/1000000)⟩⟩, ⟨.polynomial 31, [62, 32], ⟨578, true, (175697/1000000)⟩⟩]
def state3 : List Endpoint := [⟨578, true, (175697/1000000)⟩, ⟨158, true, (365223/1000000)⟩, ⟨149, true, (302243/1000000)⟩, ⟨148, true, (38423/125000)⟩, ⟨289, true, (45101/125000)⟩, ⟨259, true, (9301/31250)⟩, ⟨247, false, (333369/500000)⟩, ⟨69, true, (188331/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [94], ⟨13, true, (279/1000)⟩⟩, ⟨.polynomial 33, [74], ⟨134, false, (721/1000)⟩⟩, ⟨.polynomial 34, [83], ⟨135, false, (721/1000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [48, 75, 25, 100, 110, 92, 30], ⟨236, true, (12543/125000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 0,9, false⟩, [48, 74, 21, 101, 47, 95], ⟨69, false, (618437/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 3,1, false⟩, [49, 75, 22, 102, 4, 3], ⟨136, false, (253779/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 4,9, false⟩, [50, 76, 23, 103, 101, 8], ⟨469, true, (30889/250000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 0,5, false⟩, [15, 73, 23, 104, 52, 100], ⟨56, false, (9441/20000)⟩⟩]
def state4 : List Endpoint := [⟨56, false, (9441/20000)⟩, ⟨469, true, (30889/250000)⟩, ⟨136, false, (253779/500000)⟩, ⟨69, false, (618437/1000000)⟩, ⟨236, true, (12543/125000)⟩, ⟨135, false, (721/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (279/1000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,4,9), 6, 2,4, false⟩, [51, 1, 15, 105, 114, 93], ⟨246, true, (25241/250000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,3, false⟩, [52, 28, 99, 18, 116, 98, 37], ⟨237, true, (27143/250000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,4, false⟩, [53, 29, 100, 19, 116, 95], ⟨247, true, (334529/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,8, false⟩, [54, 30, 101, 20, 113, 34, 15], ⟨278, true, (215549/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [7, 65, 102, 28, 23, 84, 83], ⟨457, true, (137157/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,9, false⟩, [8, 66, 103, 29, 108, 6], ⟨479, true, (122943/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [55, 86, 26, 5, 101, 92, 40], ⟨368, true, (93969/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [21, 81, 30, 6, 20, 86, 73], ⟨569, true, (121543/1000000)⟩⟩]
def state5 : List Endpoint := [⟨569, true, (121543/1000000)⟩, ⟨368, true, (93969/1000000)⟩, ⟨479, true, (122943/1000000)⟩, ⟨457, true, (137157/1000000)⟩, ⟨278, true, (215549/1000000)⟩, ⟨247, true, (334529/1000000)⟩, ⟨237, true, (27143/250000)⟩, ⟨246, true, (25241/250000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨569, true, (121543/1000000)⟩, ⟨368, true, (93969/1000000)⟩, ⟨479, true, (122943/1000000)⟩, ⟨457, true, (137157/1000000)⟩, ⟨278, true, (215549/1000000)⟩, ⟨247, true, (334529/1000000)⟩, ⟨237, true, (27143/250000)⟩, ⟨56, false, (9441/20000)⟩, ⟨469, true, (30889/250000)⟩, ⟨136, false, (253779/500000)⟩, ⟨69, false, (618437/1000000)⟩, ⟨236, true, (12543/125000)⟩, ⟨135, false, (721/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨578, true, (175697/1000000)⟩, ⟨158, true, (365223/1000000)⟩, ⟨148, true, (38423/125000)⟩, ⟨47, true, (188331/500000)⟩, ⟨14, true, (18073/40000)⟩, ⟨45, true, (386641/1000000)⟩, ⟨257, true, (6977/62500)⟩, ⟨137, true, (158861/1000000)⟩, ⟨357, true, (15179/100000)⟩, ⟨358, true, (99623/1000000)⟩, ⟨29, true, (10619/100000)⟩, ⟨16, false, (281933/500000)⟩, ⟨149, false, (27055378927/50000000000)⟩, ⟨145, false, (113057984499/200000000000)⟩, ⟨349, false, (12589411207/15625000000)⟩, ⟨345, false, (46909/100000)⟩, ⟨289, false, (875981/1000000)⟩, ⟨249, false, (875981/1000000)⟩, ⟨248, false, (30758320853/50000000000)⟩, ⟨245, false, (69/100)⟩, ⟨15, false, (325280997743/500000000000)⟩, ⟨49, false, (418888077819/500000000000)⟩, ⟨14, false, (374933/500000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (393401350097/1000000000000)⟩, ⟨35, false, (867571/1000000)⟩, ⟨28, false, (354782865959/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (53091/100000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (53091/100000)⟩, ⟨34, true, (14206378709/50000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (43727010897/250000000000)⟩, ⟨24, true, (81111922181/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 25, 26, 27, 29, 36, 37, 42, 45, 47, 48, 50, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 65, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 79, 81, 82, 85, 86, 87, 88, 90, 92, 93, 94, 95, 97, 99, 101, 103, 105, 106, 107, 108, 109, 110, 111, 113, 115, 116, 117, 118, 120, 121, 122, 123] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [32, 2, 65, 5, 80, 19, 70], ⟨17, true, (26219/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [31, 59, 61, 64, 15, 20, 74], ⟨16, true, (313263/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [32, 60, 62, 65, 8, 7, 23], ⟨267, true, (19247/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,4, true⟩, [15, 53, 25, 26, 81, 41, 40], ⟨47, false, (75413/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [32, 54, 59, 7, 86, 85, 84], ⟨27, true, (117863/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [33, 55, 60, 8, 83, 82, 19], ⟨37, true, (321287/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [34, 56, 61, 9, 36, 19], ⟨347, false, (28047/50000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 1,8, false⟩, [35, 57, 62, 10, 24, 23], ⟨178, true, (22131/200000)⟩⟩]
def state6 : List Endpoint := [⟨178, true, (22131/200000)⟩, ⟨347, false, (28047/50000)⟩, ⟨37, true, (321287/1000000)⟩, ⟨27, true, (117863/1000000)⟩, ⟨47, false, (75413/125000)⟩, ⟨267, true, (19247/125000)⟩, ⟨16, true, (313263/1000000)⟩, ⟨17, true, (26219/200000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 35, [2, 47], ⟨78, true, (5059/20000)⟩⟩, ⟨.polynomial 0, [84, 7, 65], ⟨14, true, (499263/1000000)⟩⟩, ⟨.polynomial 36, [6, 85, 64], ⟨67, false, (52163/125000)⟩⟩, ⟨.polynomial 37, [83, 10, 61], ⟨15, true, (63419/200000)⟩⟩, ⟨.polynomial 38, [3, 81, 54], ⟨89, true, (8779/20000)⟩⟩, ⟨.polynomial 39, [10, 78, 57], ⟨269, true, (42497/125000)⟩⟩, ⟨.polynomial 40, [18, 79, 56], ⟨289, true, (401549/1000000)⟩⟩, ⟨.polynomial 41, [18, 70, 65], ⟨145, true, (323157/1000000)⟩⟩]
def state7 : List Endpoint := [⟨145, true, (323157/1000000)⟩, ⟨289, true, (401549/1000000)⟩, ⟨269, true, (42497/125000)⟩, ⟨89, true, (8779/20000)⟩, ⟨15, true, (63419/200000)⟩, ⟨67, false, (52163/125000)⟩, ⟨14, true, (499263/1000000)⟩, ⟨78, true, (5059/20000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 42, [71, 18, 61], ⟨149, true, (308943/1000000)⟩⟩, ⟨.polynomial 43, [70, 25, 60], ⟨489, true, (77389/250000)⟩⟩, ⟨.polynomial 44, [10, 63, 60], ⟨189, true, (59331/200000)⟩⟩, ⟨.polynomial 45, [102, 4, 44, 86, 60], ⟨239, true, (66547/500000)⟩⟩, ⟨.polynomial 4, [103, 44, 97, 87, 59], ⟨235, true, (149057/1000000)⟩⟩, ⟨.polynomial 46, [82, 22, 81, 80, 30], ⟨358, true, (28833/250000)⟩⟩, ⟨.polynomial 47, [104, 5, 12, 88, 58], ⟨124, true, (473403/1000000)⟩⟩, ⟨.polynomial 48, [101, 75, 41, 85, 16], ⟨48, true, (203767/1000000)⟩⟩]
def state8 : List Endpoint := [⟨48, true, (203767/1000000)⟩, ⟨124, true, (473403/1000000)⟩, ⟨358, true, (28833/250000)⟩, ⟨235, true, (149057/1000000)⟩, ⟨239, true, (66547/500000)⟩, ⟨189, true, (59331/200000)⟩, ⟨489, true, (77389/250000)⟩, ⟨149, true, (308943/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 49, [99, 26, 98, 78, 20], ⟨469, true, (31483/250000)⟩⟩, ⟨.polynomial 8, [93, 7, 91, 87, 54], ⟨248, true, (57917/500000)⟩⟩, ⟨.polynomial 9, [103, 77, 14, 86, 38], ⟨56, true, (246343/1000000)⟩⟩, ⟨.polynomial 50, [104, 27, 98, 87, 34], ⟨359, true, (11979/62500)⟩⟩, ⟨.polynomial 51, [18, 78, 16, 83, 56], ⟨17, true, (26861/200000)⟩⟩, ⟨.polynomial 52, [96, 11, 14, 91, 62], ⟨389, true, (107503/1000000)⟩⟩, ⟨.polynomial 12, [104, 74, 99, 5, 40], ⟨479, true, (1233/10000)⟩⟩, ⟨.polynomial 53, [73, 113, 16, 49, 96, 7, 67], ⟨278, true, (221163/1000000)⟩⟩]
def state9 : List Endpoint := [⟨278, true, (221163/1000000)⟩, ⟨479, true, (1233/10000)⟩, ⟨389, true, (107503/1000000)⟩, ⟨17, true, (26861/200000)⟩, ⟨359, true, (11979/62500)⟩, ⟨56, true, (246343/1000000)⟩, ⟨248, true, (57917/500000)⟩, ⟨469, true, (31483/250000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 54, [93, 107, 83, 110, 92, 22, 70], ⟨136, true, (50747/200000)⟩⟩, ⟨.polynomial 55, [93, 107, 33, 111, 5, 108, 71], ⟨369, true, (8471/50000)⟩⟩, ⟨.polynomial 13, [77, 24, 15, 109, 80, 10, 70], ⟨168, true, (39053/250000)⟩⟩, ⟨.polynomial 15, [110, 58, 89, 112, 53, 95, 65], ⟨67, true, (8401/40000)⟩⟩, ⟨.polynomial 56, [15, 92, 96, 13, 47, 20, 49], ⟨256, true, (7829/62500)⟩⟩, ⟨.polynomial 16, [81, 14, 102, 93, 23, 92, 64], ⟨267, true, (155779/1000000)⟩⟩, ⟨.polynomial 18, [119, 7, 110, 104, 33, 95, 74], ⟨257, true, (23173/200000)⟩⟩, ⟨.polynomial 57, [117, 89, 103, 10, 116, 94, 77], ⟨137, true, (82079/500000)⟩⟩]
def state10 : List Endpoint := [⟨137, true, (82079/500000)⟩, ⟨257, true, (23173/200000)⟩, ⟨267, true, (155779/1000000)⟩, ⟨256, true, (7829/62500)⟩, ⟨67, true, (8401/40000)⟩, ⟨168, true, (39053/250000)⟩, ⟨369, true, (8471/50000)⟩, ⟨136, true, (50747/200000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def kept11 : List Endpoint := [⟨137, true, (82079/500000)⟩, ⟨257, true, (23173/200000)⟩, ⟨267, true, (155779/1000000)⟩, ⟨256, true, (7829/62500)⟩, ⟨67, true, (8401/40000)⟩, ⟨168, true, (39053/250000)⟩, ⟨369, true, (8471/50000)⟩, ⟨136, true, (50747/200000)⟩, ⟨278, true, (221163/1000000)⟩, ⟨479, true, (1233/10000)⟩, ⟨389, true, (107503/1000000)⟩, ⟨17, true, (26861/200000)⟩, ⟨56, true, (246343/1000000)⟩, ⟨248, true, (57917/500000)⟩, ⟨48, true, (203767/1000000)⟩, ⟨358, true, (28833/250000)⟩, ⟨235, true, (149057/1000000)⟩, ⟨239, true, (66547/500000)⟩, ⟨489, true, (77389/250000)⟩, ⟨145, true, (323157/1000000)⟩, ⟨89, true, (8779/20000)⟩, ⟨67, false, (52163/125000)⟩, ⟨14, true, (499263/1000000)⟩, ⟨37, true, (321287/1000000)⟩, ⟨47, false, (75413/125000)⟩, ⟨16, true, (313263/1000000)⟩, ⟨569, true, (121543/1000000)⟩, ⟨69, false, (618437/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨578, true, (175697/1000000)⟩, ⟨45, true, (386641/1000000)⟩, ⟨29, true, (10619/100000)⟩, ⟨16, false, (281933/500000)⟩, ⟨149, false, (27055378927/50000000000)⟩, ⟨345, false, (46909/100000)⟩, ⟨289, false, (875981/1000000)⟩, ⟨249, false, (875981/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨15, false, (325280997743/500000000000)⟩, ⟨49, false, (418888077819/500000000000)⟩, ⟨14, false, (374933/500000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (393401350097/1000000000000)⟩, ⟨35, false, (867571/1000000)⟩, ⟨28, false, (354782865959/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (53091/100000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (53091/100000)⟩, ⟨34, true, (14206378709/50000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (43727010897/250000000000)⟩, ⟨24, true, (81111922181/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked11 : references state10 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 18, 19, 20, 22, 24, 27, 29, 30, 34, 36, 38, 40, 50, 52, 55, 60, 65, 66, 67, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 105, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept11 := by decide +kernel

def steps11 : List Step := [⟨.polynomial 58, [14, 48, 18, 11, 20, 57, 39], ⟨178, true, (30243/250000)⟩⟩, ⟨.polynomial 59, [31, 48, 60, 5, 72, 57, 40], ⟨567, true, (48603/500000)⟩⟩, ⟨.polynomial 60, [78, 49, 74, 8, 25, 28, 29], ⟨357, true, (84229/500000)⟩⟩, ⟨.polynomial 20, [77, 15, 63], ⟨45, true, (432343/1000000)⟩⟩, ⟨.polynomial 22, [78, 8, 60], ⟨47, true, (15841/40000)⟩⟩, ⟨.polynomial 61, [77, 16, 58], ⟨15, true, (64061/200000)⟩⟩, ⟨.polynomial 24, [10, 75, 53], ⟨69, true, (15841/40000)⟩⟩, ⟨.polynomial 25, [43, 72, 16], ⟨247, false, (659681/1000000)⟩⟩]
def state11 : List Endpoint := [⟨247, false, (659681/1000000)⟩, ⟨69, true, (15841/40000)⟩, ⟨15, true, (64061/200000)⟩, ⟨47, true, (15841/40000)⟩, ⟨45, true, (432343/1000000)⟩, ⟨357, true, (84229/500000)⟩, ⟨567, true, (48603/500000)⟩, ⟨178, true, (30243/250000)⟩] ++ kept11
theorem checked11 : replayWithCorners facts clauses kept11 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 26, [9, 73, 59], ⟨259, true, (60373/200000)⟩⟩, ⟨.polynomial 27, [17, 74, 54], ⟨289, true, (407163/1000000)⟩⟩, ⟨.polynomial 62, [74, 17, 68], ⟨134, true, (87947/200000)⟩⟩, ⟨.polynomial 28, [69, 66, 16], ⟨148, true, (85553/250000)⟩⟩, ⟨.polynomial 63, [65, 10, 62], ⟨156, true, (141603/500000)⟩⟩, ⟨.polynomial 64, [66, 42, 12], ⟨158, true, (389669/1000000)⟩⟩, ⟨.polynomial 65, [37, 35], ⟨36, true, (190227/1000000)⟩⟩, ⟨.polynomial 32, [9], ⟨13, true, (64061/200000)⟩⟩]
def state12 : List Endpoint := [⟨13, true, (64061/200000)⟩, ⟨36, true, (190227/1000000)⟩, ⟨158, true, (389669/1000000)⟩, ⟨156, true, (141603/500000)⟩, ⟨148, true, (85553/250000)⟩, ⟨134, true, (87947/200000)⟩, ⟨289, true, (407163/1000000)⟩, ⟨259, true, (60373/200000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 33, [35], ⟨134, false, (676843/1000000)⟩⟩, ⟨.polynomial 33, [6], ⟨145, false, (112053/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [59, 78, 30, 92, 100, 86, 34], ⟨236, true, (20111/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 3,1, false⟩, [59, 77, 44, 93, 3, 2], ⟨136, false, (29327/62500)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 4,5, false⟩, [60, 78, 45, 94, 16, 39], ⟨456, true, (46849/500000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 0,5, false⟩, [45, 77, 25, 95, 62, 93], ⟨56, false, (57867/125000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 4,9, false⟩, [46, 78, 26, 96, 95, 31], ⟨469, true, (125987/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,4, false⟩, [62, 0, 16, 97, 104, 89], ⟨246, true, (20287/200000)⟩⟩]
def state13 : List Endpoint := [⟨246, true, (20287/200000)⟩, ⟨469, true, (125987/1000000)⟩, ⟨56, false, (57867/125000)⟩, ⟨456, true, (46849/500000)⟩, ⟨136, false, (29327/62500)⟩, ⟨236, true, (20111/200000)⟩, ⟨145, false, (112053/200000)⟩, ⟨134, false, (676843/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,4,9), 7, 2,3, false⟩, [63, 33, 93, 19, 106, 92, 41], ⟨237, true, (6997/62500)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,4, false⟩, [64, 34, 94, 20, 106, 91], ⟨247, true, (70387/200000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,8, false⟩, [65, 35, 95, 21, 104, 39, 16], ⟨278, true, (122021/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 3,8, false⟩, [66, 36, 96, 22, 102, 90, 37], ⟨378, true, (19971/200000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [55, 75, 97, 32, 24, 7, 87], ⟨457, true, (28827/200000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,9, false⟩, [56, 76, 98, 33, 102, 6], ⟨479, true, (30827/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [67, 9, 33, 6, 97, 93, 45], ⟨368, true, (48141/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [23, 87, 33, 7, 22, 90, 82], ⟨569, true, (24489/200000)⟩⟩]
def state14 : List Endpoint := [⟨569, true, (24489/200000)⟩, ⟨368, true, (48141/500000)⟩, ⟨479, true, (30827/250000)⟩, ⟨457, true, (28827/200000)⟩, ⟨378, true, (19971/200000)⟩, ⟨278, true, (122021/500000)⟩, ⟨247, true, (70387/200000)⟩, ⟨237, true, (6997/62500)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨569, true, (24489/200000)⟩, ⟨368, true, (48141/500000)⟩, ⟨479, true, (30827/250000)⟩, ⟨457, true, (28827/200000)⟩, ⟨378, true, (19971/200000)⟩, ⟨278, true, (122021/500000)⟩, ⟨247, true, (70387/200000)⟩, ⟨237, true, (6997/62500)⟩, ⟨469, true, (125987/1000000)⟩, ⟨56, false, (57867/125000)⟩, ⟨456, true, (46849/500000)⟩, ⟨136, false, (29327/62500)⟩, ⟨236, true, (20111/200000)⟩, ⟨145, false, (112053/200000)⟩, ⟨134, false, (676843/1000000)⟩, ⟨13, true, (64061/200000)⟩, ⟨36, true, (190227/1000000)⟩, ⟨158, true, (389669/1000000)⟩, ⟨156, true, (141603/500000)⟩, ⟨148, true, (85553/250000)⟩, ⟨15, true, (64061/200000)⟩, ⟨47, true, (15841/40000)⟩, ⟨357, true, (84229/500000)⟩, ⟨137, true, (82079/500000)⟩, ⟨257, true, (23173/200000)⟩, ⟨56, true, (246343/1000000)⟩, ⟨358, true, (28833/250000)⟩, ⟨14, true, (499263/1000000)⟩, ⟨69, false, (618437/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨29, true, (10619/100000)⟩, ⟨16, false, (281933/500000)⟩, ⟨149, false, (27055378927/50000000000)⟩, ⟨345, false, (46909/100000)⟩, ⟨289, false, (875981/1000000)⟩, ⟨249, false, (875981/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨15, false, (325280997743/500000000000)⟩, ⟨49, false, (418888077819/500000000000)⟩, ⟨14, false, (374933/500000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (393401350097/1000000000000)⟩, ⟨35, false, (867571/1000000)⟩, ⟨28, false, (354782865959/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (53091/100000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (53091/100000)⟩, ⟨34, true, (14206378709/50000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (43727010897/250000000000)⟩, ⟨24, true, (81111922181/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 26, 27, 29, 32, 33, 44, 47, 54, 59, 60, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [35, 2, 63, 6, 77, 27, 68], ⟨17, true, (136131/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [34, 11, 60, 63, 16, 28, 21], ⟨16, true, (44473/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [35, 12, 61, 64, 9, 8, 26], ⟨267, true, (32061/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,4, true⟩, [32, 55, 26, 25, 78, 43, 42], ⟨47, false, (37679/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [17, 56, 60, 7, 83, 82, 81], ⟨27, true, (59043/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [18, 57, 61, 8, 80, 79, 20], ⟨37, true, (167199/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [19, 58, 62, 9, 39, 20], ⟨347, false, (530007/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 1,8, false⟩, [20, 59, 63, 10, 26, 24], ⟨178, true, (121487/1000000)⟩⟩]
def state15 : List Endpoint := [⟨178, true, (121487/1000000)⟩, ⟨347, false, (530007/1000000)⟩, ⟨37, true, (167199/500000)⟩, ⟨27, true, (59043/500000)⟩, ⟨47, false, (37679/62500)⟩, ⟨267, true, (32061/200000)⟩, ⟨16, true, (44473/125000)⟩, ⟨17, true, (136131/1000000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 66, [23, 49], ⟨18, true, (252177/1000000)⟩⟩, ⟨.polynomial 35, [3, 50], ⟨78, true, (263273/1000000)⟩⟩, ⟨.polynomial 67, [82, 35, 20], ⟨45, true, (433041/1000000)⟩⟩, ⟨.polynomial 0, [83, 9, 68], ⟨14, true, (67723/125000)⟩⟩, ⟨.polynomial 36, [8, 84, 67], ⟨67, false, (13027/31250)⟩⟩, ⟨.polynomial 37, [83, 12, 65], ⟨15, true, (322131/1000000)⟩⟩, ⟨.polynomial 38, [4, 81, 58], ⟨89, true, (449273/1000000)⟩⟩, ⟨.polynomial 39, [12, 78, 61], ⟨269, true, (69261/200000)⟩⟩]
def state16 : List Endpoint := [⟨269, true, (69261/200000)⟩, ⟨89, true, (449273/1000000)⟩, ⟨15, true, (322131/1000000)⟩, ⟨67, false, (13027/31250)⟩, ⟨14, true, (67723/125000)⟩, ⟨45, true, (433041/1000000)⟩, ⟨78, true, (263273/1000000)⟩, ⟨18, true, (252177/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 40, [21, 79, 60], ⟨289, true, (215021/500000)⟩⟩, ⟨.polynomial 41, [20, 73, 69], ⟨145, true, (66027/200000)⟩⟩, ⟨.polynomial 42, [74, 20, 65], ⟨149, true, (77327/250000)⟩⟩, ⟨.polynomial 43, [73, 27, 64], ⟨489, true, (311987/1000000)⟩⟩, ⟨.polynomial 44, [12, 67, 64], ⟨189, true, (307487/1000000)⟩⟩, ⟨.polynomial 45, [101, 4, 51, 86, 64], ⟨239, true, (140563/1000000)⟩⟩, ⟨.polynomial 4, [102, 48, 96, 87, 63], ⟨235, true, (152771/1000000)⟩⟩, ⟨.polynomial 68, [38, 49, 96, 83, 65], ⟨138, true, (99491/1000000)⟩⟩]
def state17 : List Endpoint := [⟨138, true, (99491/1000000)⟩, ⟨235, true, (152771/1000000)⟩, ⟨239, true, (140563/1000000)⟩, ⟨189, true, (307487/1000000)⟩, ⟨489, true, (311987/1000000)⟩, ⟨149, true, (77327/250000)⟩, ⟨145, true, (66027/200000)⟩, ⟨289, true, (215021/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 46, [84, 25, 83, 0, 35], ⟨358, true, (8041/62500)⟩⟩, ⟨.polynomial 47, [104, 6, 13, 89, 63], ⟨124, true, (254349/500000)⟩⟩, ⟨.polynomial 48, [101, 79, 47, 87, 19], ⟨48, true, (219057/1000000)⟩⟩, ⟨.polynomial 69, [16, 84, 99, 9, 66], ⟨456, true, (1893/20000)⟩⟩, ⟨.polynomial 49, [100, 30, 99, 83, 24], ⟨469, true, (394/3125)⟩⟩, ⟨.polynomial 70, [95, 48, 3, 90, 43], ⟨248, true, (116917/1000000)⟩⟩, ⟨.polynomial 9, [104, 48, 16, 89, 59], ⟨56, true, (25009/100000)⟩⟩, ⟨.polynomial 50, [105, 31, 100, 90, 40], ⟨359, true, (24559/125000)⟩⟩]
def state18 : List Endpoint := [⟨359, true, (24559/125000)⟩, ⟨56, true, (25009/100000)⟩, ⟨248, true, (116917/1000000)⟩, ⟨469, true, (394/3125)⟩, ⟨456, true, (1893/20000)⟩, ⟨48, true, (219057/1000000)⟩, ⟨124, true, (254349/500000)⟩, ⟨358, true, (8041/62500)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 51, [20, 84, 18, 88, 45], ⟨17, true, (143403/1000000)⟩⟩, ⟨.polynomial 12, [104, 79, 100, 4, 61], ⟨479, true, (61661/500000)⟩⟩, ⟨.polynomial 53, [78, 113, 17, 55, 97, 7, 72], ⟨278, true, (24561/100000)⟩⟩, ⟨.polynomial 54, [95, 107, 53, 110, 94, 23, 75], ⟨136, true, (130599/500000)⟩⟩, ⟨.polynomial 55, [95, 107, 36, 111, 4, 108, 76], ⟨369, true, (4261/25000)⟩⟩, ⟨.polynomial 13, [82, 25, 16, 109, 85, 10, 75], ⟨168, true, (167227/1000000)⟩⟩, ⟨.polynomial 15, [110, 60, 93, 112, 59, 97, 71], ⟨67, true, (13573/62500)⟩⟩, ⟨.polynomial 56, [16, 96, 98, 13, 51, 21, 53], ⟨256, true, (139933/1000000)⟩⟩]
def state19 : List Endpoint := [⟨256, true, (139933/1000000)⟩, ⟨67, true, (13573/62500)⟩, ⟨168, true, (167227/1000000)⟩, ⟨369, true, (4261/25000)⟩, ⟨136, true, (130599/500000)⟩, ⟨278, true, (24561/100000)⟩, ⟨479, true, (61661/500000)⟩, ⟨17, true, (143403/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨256, true, (139933/1000000)⟩, ⟨67, true, (13573/62500)⟩, ⟨168, true, (167227/1000000)⟩, ⟨369, true, (4261/25000)⟩, ⟨136, true, (130599/500000)⟩, ⟨278, true, (24561/100000)⟩, ⟨479, true, (61661/500000)⟩, ⟨17, true, (143403/1000000)⟩, ⟨56, true, (25009/100000)⟩, ⟨248, true, (116917/1000000)⟩, ⟨456, true, (1893/20000)⟩, ⟨48, true, (219057/1000000)⟩, ⟨124, true, (254349/500000)⟩, ⟨358, true, (8041/62500)⟩, ⟨138, true, (99491/1000000)⟩, ⟨235, true, (152771/1000000)⟩, ⟨239, true, (140563/1000000)⟩, ⟨489, true, (311987/1000000)⟩, ⟨145, true, (66027/200000)⟩, ⟨269, true, (69261/200000)⟩, ⟨89, true, (449273/1000000)⟩, ⟨67, false, (13027/31250)⟩, ⟨14, true, (67723/125000)⟩, ⟨45, true, (433041/1000000)⟩, ⟨18, true, (252177/1000000)⟩, ⟨37, true, (167199/500000)⟩, ⟨27, true, (59043/500000)⟩, ⟨47, false, (37679/62500)⟩, ⟨16, true, (44473/125000)⟩, ⟨569, true, (24489/200000)⟩, ⟨378, true, (19971/200000)⟩, ⟨56, false, (57867/125000)⟩, ⟨134, false, (676843/1000000)⟩, ⟨13, true, (64061/200000)⟩, ⟨36, true, (190227/1000000)⟩, ⟨69, false, (618437/1000000)⟩, ⟨29, true, (10619/100000)⟩, ⟨16, false, (281933/500000)⟩, ⟨149, false, (27055378927/50000000000)⟩, ⟨345, false, (46909/100000)⟩, ⟨289, false, (875981/1000000)⟩, ⟨249, false, (875981/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨15, false, (325280997743/500000000000)⟩, ⟨49, false, (418888077819/500000000000)⟩, ⟨14, false, (374933/500000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (393401350097/1000000000000)⟩, ⟨35, false, (867571/1000000)⟩, ⟨28, false, (354782865959/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (53091/100000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (53091/100000)⟩, ⟨34, true, (14206378709/50000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (43727010897/250000000000)⟩, ⟨24, true, (81111922181/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked20 : references state19 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17, 18, 20, 22, 24, 25, 27, 28, 29, 31, 34, 35, 36, 38, 40, 44, 49, 54, 55, 56, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.polynomial 16, [52, 12, 69, 63, 19, 62, 38], ⟨267, true, (40733/250000)⟩⟩, ⟨.polynomial 18, [85, 7, 77, 71, 27, 65, 45], ⟨257, true, (57947/500000)⟩⟩, ⟨.polynomial 71, [82, 57, 67, 9, 36, 60, 33], ⟨137, true, (86839/500000)⟩⟩, ⟨.polynomial 58, [14, 56, 20, 10, 23, 65, 47], ⟨178, true, (127593/1000000)⟩⟩, ⟨.polynomial 59, [27, 56, 68, 5, 79, 65, 48], ⟨567, true, (103149/1000000)⟩⟩, ⟨.polynomial 60, [85, 57, 81, 8, 30, 34, 40], ⟨357, true, (42919/250000)⟩⟩, ⟨.polynomial 72, [87, 2, 28, 36, 39, 65, 38], ⟨78, true, (265523/1000000)⟩⟩, ⟨.polynomial 20, [85, 15, 17], ⟨45, true, (21887/50000)⟩⟩]
def state20 : List Endpoint := [⟨45, true, (21887/50000)⟩, ⟨78, true, (265523/1000000)⟩, ⟨357, true, (42919/250000)⟩, ⟨567, true, (103149/1000000)⟩, ⟨178, true, (127593/1000000)⟩, ⟨137, true, (86839/500000)⟩, ⟨257, true, (57947/500000)⟩, ⟨267, true, (40733/250000)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 22, [86, 9, 69], ⟨47, true, (12599/31250)⟩⟩, ⟨.polynomial 61, [85, 16, 67], ⟨15, true, (329403/1000000)⟩⟩, ⟨.polynomial 24, [11, 83, 62], ⟨69, true, (12599/31250)⟩⟩, ⟨.polynomial 73, [4, 84, 61], ⟨89, true, (451523/1000000)⟩⟩, ⟨.polynomial 25, [53, 81, 18], ⟨247, false, (659659/1000000)⟩⟩, ⟨.polynomial 26, [11, 82, 69], ⟨259, true, (150947/500000)⟩⟩, ⟨.polynomial 27, [19, 83, 64], ⟨289, true, (43161/100000)⟩⟩, ⟨.polynomial 74, [83, 80, 25], ⟨345, true, (5613/20000)⟩⟩]
def state21 : List Endpoint := [⟨345, true, (5613/20000)⟩, ⟨289, true, (43161/100000)⟩, ⟨259, true, (150947/500000)⟩, ⟨247, false, (659659/1000000)⟩, ⟨89, true, (451523/1000000)⟩, ⟨69, true, (12599/31250)⟩, ⟨15, true, (329403/1000000)⟩, ⟨47, true, (12599/31250)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 62, [84, 20, 79], ⟨134, true, (223599/500000)⟩⟩, ⟨.polynomial 28, [80, 77, 19], ⟨148, true, (353227/1000000)⟩⟩, ⟨.polynomial 63, [76, 13, 73], ⟨156, true, (289149/1000000)⟩⟩, ⟨.polynomial 75, [15, 72, 69], ⟨189, true, (313593/1000000)⟩⟩, ⟨.polynomial 65, [45, 41], ⟨36, true, (198133/1000000)⟩⟩, ⟨.polynomial 32, [11], ⟨13, true, (329403/1000000)⟩⟩, ⟨.polynomial 33, [40], ⟨134, false, (133973/200000)⟩⟩, ⟨.polynomial 33, [6], ⟨145, false, (276401/500000)⟩⟩]
def state22 : List Endpoint := [⟨145, false, (276401/500000)⟩, ⟨134, false, (133973/200000)⟩, ⟨13, true, (329403/1000000)⟩, ⟨36, true, (198133/1000000)⟩, ⟨189, true, (313593/1000000)⟩, ⟨156, true, (289149/1000000)⟩, ⟨148, true, (353227/1000000)⟩, ⟨134, true, (223599/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 34, [8], ⟨135, false, (14387/20000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [71, 35, 33, 103, 111, 97, 40], ⟨236, true, (1579/15625)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 3,1, false⟩, [71, 89, 54, 104, 4, 3], ⟨136, false, (57857/125000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 4,5, false⟩, [72, 90, 55, 105, 19, 45], ⟨456, true, (95233/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 0,5, false⟩, [55, 89, 29, 106, 74, 104], ⟨56, false, (46277/100000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 4,9, false⟩, [56, 90, 30, 107, 106, 35], ⟨469, true, (126083/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,4, false⟩, [74, 0, 19, 108, 115, 100], ⟨246, true, (101453/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 5,1, true⟩, [75, 1, 20, 109, 74, 7, 88], ⟨156, false, (20839/40000)⟩⟩]
def state23 : List Endpoint := [⟨156, false, (20839/40000)⟩, ⟨246, true, (101453/1000000)⟩, ⟨469, true, (126083/1000000)⟩, ⟨56, false, (46277/100000)⟩, ⟨456, true, (95233/1000000)⟩, ⟨136, false, (57857/125000)⟩, ⟨236, true, (1579/15625)⟩, ⟨135, false, (14387/20000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,4,9), 7, 2,3, false⟩, [76, 38, 105, 23, 118, 104, 48], ⟨237, true, (115889/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,4, false⟩, [77, 39, 106, 24, 118, 103], ⟨247, true, (357857/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,8, false⟩, [78, 40, 107, 25, 116, 43, 19], ⟨278, true, (129303/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,6, false⟩, [78, 93, 42, 111, 14, 100, 39], ⟨367, true, (132073/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [71, 88, 109, 37, 28, 8, 100], ⟨457, true, (145177/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,9, false⟩, [72, 89, 110, 38, 114, 7], ⟨479, true, (123323/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [80, 10, 38, 7, 109, 105, 51], ⟨368, true, (49121/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [26, 100, 38, 8, 25, 103, 95], ⟨569, true, (2449/20000)⟩⟩]
def state24 : List Endpoint := [⟨569, true, (2449/20000)⟩, ⟨368, true, (49121/500000)⟩, ⟨479, true, (123323/1000000)⟩, ⟨457, true, (145177/1000000)⟩, ⟨367, true, (132073/1000000)⟩, ⟨278, true, (129303/500000)⟩, ⟨247, true, (357857/1000000)⟩, ⟨237, true, (115889/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨569, true, (2449/20000)⟩, ⟨368, true, (49121/500000)⟩, ⟨479, true, (123323/1000000)⟩, ⟨457, true, (145177/1000000)⟩, ⟨367, true, (132073/1000000)⟩, ⟨278, true, (129303/500000)⟩, ⟨247, true, (357857/1000000)⟩, ⟨237, true, (115889/1000000)⟩, ⟨156, false, (20839/40000)⟩, ⟨469, true, (126083/1000000)⟩, ⟨56, false, (46277/100000)⟩, ⟨456, true, (95233/1000000)⟩, ⟨136, false, (57857/125000)⟩, ⟨236, true, (1579/15625)⟩, ⟨135, false, (14387/20000)⟩, ⟨145, false, (276401/500000)⟩, ⟨134, false, (133973/200000)⟩, ⟨13, true, (329403/1000000)⟩, ⟨36, true, (198133/1000000)⟩, ⟨189, true, (313593/1000000)⟩, ⟨156, true, (289149/1000000)⟩, ⟨148, true, (353227/1000000)⟩, ⟨89, true, (451523/1000000)⟩, ⟨15, true, (329403/1000000)⟩, ⟨47, true, (12599/31250)⟩, ⟨357, true, (42919/250000)⟩, ⟨567, true, (103149/1000000)⟩, ⟨137, true, (86839/500000)⟩, ⟨257, true, (57947/500000)⟩, ⟨56, true, (25009/100000)⟩, ⟨48, true, (219057/1000000)⟩, ⟨358, true, (8041/62500)⟩, ⟨138, true, (99491/1000000)⟩, ⟨14, true, (67723/125000)⟩, ⟨18, true, (252177/1000000)⟩, ⟨69, false, (618437/1000000)⟩, ⟨29, true, (10619/100000)⟩, ⟨16, false, (281933/500000)⟩, ⟨149, false, (27055378927/50000000000)⟩, ⟨345, false, (46909/100000)⟩, ⟨289, false, (875981/1000000)⟩, ⟨249, false, (875981/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨15, false, (325280997743/500000000000)⟩, ⟨49, false, (418888077819/500000000000)⟩, ⟨14, false, (374933/500000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (393401350097/1000000000000)⟩, ⟨35, false, (867571/1000000)⟩, ⟨28, false, (354782865959/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (53091/100000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (53091/100000)⟩, ⟨34, true, (14206378709/50000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (43727010897/250000000000)⟩, ⟨24, true, (81111922181/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 28, 30, 31, 34, 35, 37, 38, 48, 51, 53, 54, 62, 64, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [39, 11, 65, 68, 17, 33, 23], ⟨16, true, (92877/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [40, 12, 66, 69, 8, 7, 29], ⟨267, true, (163861/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,4, true⟩, [16, 60, 29, 27, 83, 48, 47], ⟨47, false, (300867/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [18, 61, 65, 6, 88, 87, 86], ⟨27, true, (4737/40000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [19, 62, 66, 7, 85, 84, 21], ⟨37, true, (168767/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [20, 63, 67, 8, 38, 28], ⟨17, true, (146563/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [44, 59, 8, 68, 36, 40, 28], ⟨78, true, (266559/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,8, false⟩, [15, 62, 33, 65, 38, 39, 8], ⟨378, true, (51959/500000)⟩⟩]
def state25 : List Endpoint := [⟨378, true, (51959/500000)⟩, ⟨78, true, (266559/1000000)⟩, ⟨17, true, (146563/1000000)⟩, ⟨37, true, (168767/500000)⟩, ⟨27, true, (4737/40000)⟩, ⟨47, false, (300867/500000)⟩, ⟨267, true, (163861/1000000)⟩, ⟨16, true, (92877/250000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 67, [86, 37, 19], ⟨45, true, (438323/1000000)⟩⟩, ⟨.polynomial 0, [87, 8, 72], ⟨14, true, (139377/250000)⟩⟩, ⟨.polynomial 36, [7, 88, 71], ⟨67, false, (207867/500000)⟩⟩, ⟨.polynomial 37, [87, 5, 69], ⟨15, true, (332563/1000000)⟩⟩, ⟨.polynomial 38, [5, 85, 62], ⟨89, true, (452559/1000000)⟩⟩, ⟨.polynomial 39, [11, 82, 65], ⟨269, true, (349861/1000000)⟩⟩, ⟨.polynomial 40, [19, 83, 64], ⟨289, true, (222303/500000)⟩⟩, ⟨.polynomial 76, [83, 19, 76], ⟨347, true, (318073/1000000)⟩⟩]
def state26 : List Endpoint := [⟨347, true, (318073/1000000)⟩, ⟨289, true, (222303/500000)⟩, ⟨269, true, (349861/1000000)⟩, ⟨89, true, (452559/1000000)⟩, ⟨15, true, (332563/1000000)⟩, ⟨67, false, (207867/500000)⟩, ⟨14, true, (139377/250000)⟩, ⟨45, true, (438323/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 41, [19, 78, 74], ⟨145, true, (331177/1000000)⟩⟩, ⟨.polynomial 42, [79, 19, 70], ⟨149, true, (309323/1000000)⟩⟩, ⟨.polynomial 43, [78, 27, 69], ⟨489, true, (312083/1000000)⟩⟩, ⟨.polynomial 4, [105, 50, 99, 90, 66], ⟨235, true, (155921/1000000)⟩⟩, ⟨.polynomial 68, [37, 51, 99, 86, 68], ⟨138, true, (105759/1000000)⟩⟩, ⟨.polynomial 46, [87, 22, 86, 0, 33], ⟨358, true, (8371/62500)⟩⟩, ⟨.polynomial 47, [107, 4, 12, 92, 66], ⟨124, true, (260863/500000)⟩⟩, ⟨.polynomial 77, [104, 44, 13, 90, 39], ⟨48, true, (28403/125000)⟩⟩]
def state27 : List Endpoint := [⟨48, true, (28403/125000)⟩, ⟨124, true, (260863/500000)⟩, ⟨358, true, (8371/62500)⟩, ⟨138, true, (105759/1000000)⟩, ⟨235, true, (155921/1000000)⟩, ⟨489, true, (312083/1000000)⟩, ⟨149, true, (309323/1000000)⟩, ⟨145, true, (331177/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 78, [105, 85, 102, 8, 21], ⟨346, true, (5817/62500)⟩⟩, ⟨.polynomial 69, [16, 88, 103, 8, 70], ⟨456, true, (19087/200000)⟩⟩, ⟨.polynomial 49, [104, 28, 103, 87, 23], ⟨469, true, (1579/12500)⟩⟩, ⟨.polynomial 70, [99, 48, 4, 94, 43], ⟨248, true, (121473/1000000)⟩⟩, ⟨.polynomial 9, [108, 48, 16, 93, 42], ⟨56, true, (128199/500000)⟩⟩, ⟨.polynomial 50, [109, 29, 104, 94, 39], ⟨359, true, (49137/250000)⟩⟩, ⟨.polynomial 51, [20, 88, 18, 92, 45], ⟨17, true, (7487/50000)⟩⟩, ⟨.polynomial 12, [108, 83, 104, 4, 66], ⟨479, true, (61679/500000)⟩⟩]
def state28 : List Endpoint := [⟨479, true, (61679/500000)⟩, ⟨17, true, (7487/50000)⟩, ⟨359, true, (49137/250000)⟩, ⟨56, true, (128199/500000)⟩, ⟨248, true, (121473/1000000)⟩, ⟨469, true, (1579/12500)⟩, ⟨456, true, (19087/200000)⟩, ⟨346, true, (5817/62500)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨479, true, (61679/500000)⟩, ⟨17, true, (7487/50000)⟩, ⟨359, true, (49137/250000)⟩, ⟨56, true, (128199/500000)⟩, ⟨248, true, (121473/1000000)⟩, ⟨456, true, (19087/200000)⟩, ⟨346, true, (5817/62500)⟩, ⟨48, true, (28403/125000)⟩, ⟨124, true, (260863/500000)⟩, ⟨358, true, (8371/62500)⟩, ⟨138, true, (105759/1000000)⟩, ⟨235, true, (155921/1000000)⟩, ⟨489, true, (312083/1000000)⟩, ⟨145, true, (331177/1000000)⟩, ⟨289, true, (222303/500000)⟩, ⟨269, true, (349861/1000000)⟩, ⟨89, true, (452559/1000000)⟩, ⟨67, false, (207867/500000)⟩, ⟨14, true, (139377/250000)⟩, ⟨45, true, (438323/1000000)⟩, ⟨378, true, (51959/500000)⟩, ⟨37, true, (168767/500000)⟩, ⟨27, true, (4737/40000)⟩, ⟨47, false, (300867/500000)⟩, ⟨16, true, (92877/250000)⟩, ⟨569, true, (2449/20000)⟩, ⟨367, true, (132073/1000000)⟩, ⟨56, false, (46277/100000)⟩, ⟨236, true, (1579/15625)⟩, ⟨134, false, (133973/200000)⟩, ⟨13, true, (329403/1000000)⟩, ⟨36, true, (198133/1000000)⟩, ⟨189, true, (313593/1000000)⟩, ⟨156, true, (289149/1000000)⟩, ⟨47, true, (12599/31250)⟩, ⟨357, true, (42919/250000)⟩, ⟨69, false, (618437/1000000)⟩, ⟨29, true, (10619/100000)⟩, ⟨16, false, (281933/500000)⟩, ⟨149, false, (27055378927/50000000000)⟩, ⟨345, false, (46909/100000)⟩, ⟨289, false, (875981/1000000)⟩, ⟨249, false, (875981/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨15, false, (325280997743/500000000000)⟩, ⟨49, false, (418888077819/500000000000)⟩, ⟨14, false, (374933/500000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (393401350097/1000000000000)⟩, ⟨35, false, (867571/1000000)⟩, ⟨28, false, (354782865959/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (53091/100000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (53091/100000)⟩, ⟨34, true, (14206378709/50000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (43727010897/250000000000)⟩, ⟨24, true, (81111922181/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 18, 19, 21, 22, 23, 24, 27, 28, 29, 31, 32, 36, 42, 45, 48, 49, 50, 51, 52, 56, 57, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.polynomial 54, [67, 78, 33, 81, 66, 18, 47], ⟨136, true, (53153/200000)⟩⟩, ⟨.polynomial 55, [67, 78, 26, 82, 3, 79, 48], ⟨369, true, (42613/250000)⟩⟩, ⟨.polynomial 13, [54, 20, 34, 80, 57, 9, 47], ⟨168, true, (17237/100000)⟩⟩, ⟨.polynomial 15, [81, 38, 65, 83, 37, 69, 43], ⟨67, true, (109611/500000)⟩⟩, ⟨.polynomial 56, [15, 68, 70, 12, 32, 17, 33], ⟨256, true, (144041/1000000)⟩⟩, ⟨.polynomial 16, [58, 13, 74, 69, 20, 68, 44], ⟨267, true, (165783/1000000)⟩⟩, ⟨.polynomial 18, [90, 6, 82, 76, 28, 71, 51], ⟨257, true, (5797/50000)⟩⟩, ⟨.polynomial 71, [87, 63, 73, 8, 38, 66, 34], ⟨137, true, (176603/1000000)⟩⟩]
def state29 : List Endpoint := [⟨137, true, (176603/1000000)⟩, ⟨257, true, (5797/50000)⟩, ⟨267, true, (165783/1000000)⟩, ⟨256, true, (144041/1000000)⟩, ⟨67, true, (109611/500000)⟩, ⟨168, true, (17237/100000)⟩, ⟨369, true, (42613/250000)⟩, ⟨136, true, (53153/200000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 58, [15, 62, 20, 9, 24, 71, 53], ⟨178, true, (131241/1000000)⟩⟩, ⟨.polynomial 59, [28, 62, 74, 5, 84, 71, 54], ⟨567, true, (25991/250000)⟩⟩, ⟨.polynomial 60, [90, 63, 86, 8, 31, 35, 46], ⟨357, true, (172301/1000000)⟩⟩, ⟨.polynomial 72, [92, 2, 29, 31, 41, 71, 40], ⟨78, true, (279351/1000000)⟩⟩, ⟨.polynomial 20, [90, 15, 17], ⟨45, true, (444833/1000000)⟩⟩, ⟨.polynomial 22, [91, 9, 75], ⟨47, true, (202611/500000)⟩⟩, ⟨.polynomial 61, [90, 15, 73], ⟨15, true, (16787/50000)⟩⟩, ⟨.polynomial 24, [11, 88, 68], ⟨69, true, (202611/500000)⟩⟩]
def state30 : List Endpoint := [⟨69, true, (202611/500000)⟩, ⟨15, true, (16787/50000)⟩, ⟨47, true, (202611/500000)⟩, ⟨45, true, (444833/1000000)⟩, ⟨78, true, (279351/1000000)⟩, ⟨357, true, (172301/1000000)⟩, ⟨567, true, (25991/250000)⟩, ⟨178, true, (131241/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 73, [4, 89, 67], ⟨89, true, (465351/1000000)⟩⟩, ⟨.polynomial 25, [59, 86, 17], ⟨247, false, (659623/1000000)⟩⟩, ⟨.polynomial 26, [11, 87, 75], ⟨259, true, (15097/50000)⟩⟩, ⟨.polynomial 79, [13, 88, 72], ⟨269, true, (351783/1000000)⟩⟩, ⟨.polynomial 74, [26, 86, 25], ⟨345, true, (281507/1000000)⟩⟩, ⟨.polynomial 62, [27, 20, 85], ⟨134, true, (451837/1000000)⟩⟩, ⟨.polynomial 80, [28, 48, 84], ⟨347, true, (63629/200000)⟩⟩, ⟨.polynomial 28, [87, 84, 20], ⟨148, true, (35837/100000)⟩⟩]
def state31 : List Endpoint := [⟨148, true, (35837/100000)⟩, ⟨347, true, (63629/200000)⟩, ⟨134, true, (451837/1000000)⟩, ⟨345, true, (281507/1000000)⟩, ⟨269, true, (351783/1000000)⟩, ⟨259, true, (15097/50000)⟩, ⟨247, false, (659623/1000000)⟩, ⟨89, true, (465351/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 63, [83, 14, 80], ⟨156, true, (72491/250000)⟩⟩, ⟨.polynomial 75, [16, 79, 76], ⟨189, true, (317241/1000000)⟩⟩, ⟨.polynomial 65, [47, 43], ⟨36, true, (50091/250000)⟩⟩, ⟨.polynomial 32, [12], ⟨13, true, (16787/50000)⟩⟩, ⟨.polynomial 33, [41], ⟨134, false, (668823/1000000)⟩⟩, ⟨.polynomial 33, [7], ⟨145, false, (548163/1000000)⟩⟩, ⟨.polynomial 34, [9], ⟨135, false, (718493/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [78, 36, 34, 109, 117, 103, 42], ⟨236, true, (2537/25000)⟩⟩]
def state32 : List Endpoint := [⟨236, true, (2537/25000)⟩, ⟨135, false, (718493/1000000)⟩, ⟨145, false, (548163/1000000)⟩, ⟨134, false, (668823/1000000)⟩, ⟨13, true, (16787/50000)⟩, ⟨36, true, (50091/250000)⟩, ⟨189, true, (317241/1000000)⟩, ⟨156, true, (72491/250000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨236, true, (2537/25000)⟩, ⟨135, false, (718493/1000000)⟩, ⟨145, false, (548163/1000000)⟩, ⟨134, false, (668823/1000000)⟩, ⟨13, true, (16787/50000)⟩, ⟨36, true, (50091/250000)⟩, ⟨189, true, (317241/1000000)⟩, ⟨156, true, (72491/250000)⟩, ⟨148, true, (35837/100000)⟩, ⟨347, true, (63629/200000)⟩, ⟨269, true, (351783/1000000)⟩, ⟨259, true, (15097/50000)⟩, ⟨247, false, (659623/1000000)⟩, ⟨89, true, (465351/1000000)⟩, ⟨69, true, (202611/500000)⟩, ⟨15, true, (16787/50000)⟩, ⟨47, true, (202611/500000)⟩, ⟨45, true, (444833/1000000)⟩, ⟨357, true, (172301/1000000)⟩, ⟨567, true, (25991/250000)⟩, ⟨137, true, (176603/1000000)⟩, ⟨267, true, (165783/1000000)⟩, ⟨256, true, (144041/1000000)⟩, ⟨67, true, (109611/500000)⟩, ⟨136, true, (53153/200000)⟩, ⟨479, true, (61679/500000)⟩, ⟨17, true, (7487/50000)⟩, ⟨56, true, (128199/500000)⟩, ⟨248, true, (121473/1000000)⟩, ⟨358, true, (8371/62500)⟩, ⟨138, true, (105759/1000000)⟩, ⟨145, true, (331177/1000000)⟩, ⟨289, true, (222303/500000)⟩, ⟨14, true, (139377/250000)⟩, ⟨47, false, (300867/500000)⟩, ⟨16, true, (92877/250000)⟩, ⟨69, false, (618437/1000000)⟩, ⟨29, true, (10619/100000)⟩, ⟨16, false, (281933/500000)⟩, ⟨149, false, (27055378927/50000000000)⟩, ⟨345, false, (46909/100000)⟩, ⟨289, false, (875981/1000000)⟩, ⟨249, false, (875981/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨15, false, (325280997743/500000000000)⟩, ⟨49, false, (418888077819/500000000000)⟩, ⟨14, false, (374933/500000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (393401350097/1000000000000)⟩, ⟨35, false, (867571/1000000)⟩, ⟨28, false, (354782865959/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (53091/100000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (53091/100000)⟩, ⟨34, true, (14206378709/50000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (43727010897/250000000000)⟩, ⟨24, true, (81111922181/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 24, 26, 27, 28, 31, 32, 33, 35, 36, 41, 42, 45, 46, 50, 55, 56, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(0,4,1), 6, 3,1, false⟩, [46, 64, 35, 77, 4, 3], ⟨136, false, (461287/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 4,5, false⟩, [47, 65, 36, 78, 18, 32], ⟨456, true, (48121/500000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 0,5, false⟩, [36, 64, 25, 79, 49, 77], ⟨56, false, (462343/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 3,4, false⟩, [37, 65, 26, 80, 83, 12], ⟨346, true, (93083/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 4,9, false⟩, [38, 66, 27, 81, 80, 29], ⟨469, true, (5053/40000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,4, false⟩, [50, 0, 19, 82, 89, 75], ⟨246, true, (203/2000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 5,1, true⟩, [51, 1, 20, 83, 50, 8, 64], ⟨156, false, (129623/250000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,8, false⟩, [52, 32, 79, 23, 88, 35, 39], ⟨278, true, (66557/250000)⟩⟩]
def state33 : List Endpoint := [⟨278, true, (66557/250000)⟩, ⟨156, false, (129623/250000)⟩, ⟨246, true, (203/2000)⟩, ⟨469, true, (5053/40000)⟩, ⟨346, true, (93083/1000000)⟩, ⟨56, false, (462343/1000000)⟩, ⟨456, true, (48121/500000)⟩, ⟨136, false, (461287/1000000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 3,6, false⟩, [52, 67, 34, 83, 13, 74, 32], ⟨367, true, (26609/200000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [45, 62, 81, 32, 26, 7, 74], ⟨457, true, (29279/200000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,9, false⟩, [46, 63, 82, 33, 86, 5], ⟨479, true, (123359/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [54, 9, 33, 5, 82, 79, 40], ⟨368, true, (99021/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [24, 74, 33, 6, 23, 77, 69], ⟨569, true, (61229/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [53, 11, 79, 9, 17, 46, 28], ⟨16, true, (189853/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,4, true⟩, [15, 73, 34, 32, 94, 61, 60], ⟨47, false, (300657/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [17, 74, 78, 5, 99, 98, 97], ⟨27, true, (1483/12500)⟩⟩]
def state34 : List Endpoint := [⟨27, true, (1483/12500)⟩, ⟨47, false, (300657/500000)⟩, ⟨16, true, (189853/500000)⟩, ⟨569, true, (61229/500000)⟩, ⟨368, true, (99021/1000000)⟩, ⟨479, true, (123359/1000000)⟩, ⟨457, true, (29279/200000)⟩, ⟨367, true, (26609/200000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [18, 75, 79, 6, 96, 95, 20], ⟨37, true, (339779/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [19, 76, 80, 7, 50, 32], ⟨17, true, (75773/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,8, false⟩, [11, 74, 37, 77, 47, 48, 6], ⟨378, true, (53317/500000)⟩⟩, ⟨.polynomial 67, [96, 46, 17], ⟨45, true, (11141/25000)⟩⟩, ⟨.polynomial 0, [97, 6, 84], ⟨14, true, (282853/500000)⟩⟩, ⟨.polynomial 36, [6, 98, 83], ⟨67, false, (207657/500000)⟩⟩, ⟨.polynomial 37, [97, 4, 81], ⟨15, true, (168773/500000)⟩⟩, ⟨.polynomial 40, [15, 92, 74], ⟨289, true, (113057/250000)⟩⟩]
def state35 : List Endpoint := [⟨289, true, (113057/250000)⟩, ⟨15, true, (168773/500000)⟩, ⟨67, false, (207657/500000)⟩, ⟨14, true, (282853/500000)⟩, ⟨45, true, (11141/25000)⟩, ⟨378, true, (53317/500000)⟩, ⟨17, true, (75773/500000)⟩, ⟨37, true, (339779/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 76, [20, 15, 86], ⟨347, true, (39891/125000)⟩⟩, ⟨.polynomial 41, [15, 88, 84], ⟨145, true, (66479/200000)⟩⟩, ⟨.polynomial 42, [89, 15, 80], ⟨149, true, (309359/1000000)⟩⟩, ⟨.polynomial 43, [88, 22, 79], ⟨489, true, (12493/40000)⟩⟩, ⟨.polynomial 45, [113, 4, 65, 99, 78], ⟨239, true, (146379/1000000)⟩⟩, ⟨.polynomial 81, [100, 99, 0, 57, 70], ⟨234, true, (46989/500000)⟩⟩, ⟨.polynomial 4, [115, 59, 109, 101, 78], ⟨235, true, (157169/1000000)⟩⟩, ⟨.polynomial 68, [35, 60, 109, 98, 80], ⟨138, true, (108743/1000000)⟩⟩]
def state36 : List Endpoint := [⟨138, true, (108743/1000000)⟩, ⟨235, true, (157169/1000000)⟩, ⟨234, true, (46989/500000)⟩, ⟨239, true, (146379/1000000)⟩, ⟨489, true, (12493/40000)⟩, ⟨149, true, (309359/1000000)⟩, ⟨145, true, (66479/200000)⟩, ⟨347, true, (39891/125000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨138, true, (108743/1000000)⟩, ⟨235, true, (157169/1000000)⟩, ⟨234, true, (46989/500000)⟩, ⟨489, true, (12493/40000)⟩, ⟨149, true, (309359/1000000)⟩, ⟨145, true, (66479/200000)⟩, ⟨347, true, (39891/125000)⟩, ⟨289, true, (113057/250000)⟩, ⟨15, true, (168773/500000)⟩, ⟨67, false, (207657/500000)⟩, ⟨14, true, (282853/500000)⟩, ⟨45, true, (11141/25000)⟩, ⟨378, true, (53317/500000)⟩, ⟨37, true, (339779/1000000)⟩, ⟨27, true, (1483/12500)⟩, ⟨47, false, (300657/500000)⟩, ⟨16, true, (189853/500000)⟩, ⟨569, true, (61229/500000)⟩, ⟨368, true, (99021/1000000)⟩, ⟨479, true, (123359/1000000)⟩, ⟨367, true, (26609/200000)⟩, ⟨56, false, (462343/1000000)⟩, ⟨136, false, (461287/1000000)⟩, ⟨236, true, (2537/25000)⟩, ⟨135, false, (718493/1000000)⟩, ⟨145, false, (548163/1000000)⟩, ⟨134, false, (668823/1000000)⟩, ⟨13, true, (16787/50000)⟩, ⟨36, true, (50091/250000)⟩, ⟨189, true, (317241/1000000)⟩, ⟨156, true, (72491/250000)⟩, ⟨148, true, (35837/100000)⟩, ⟨269, true, (351783/1000000)⟩, ⟨89, true, (465351/1000000)⟩, ⟨47, true, (202611/500000)⟩, ⟨357, true, (172301/1000000)⟩, ⟨69, false, (618437/1000000)⟩, ⟨29, true, (10619/100000)⟩, ⟨16, false, (281933/500000)⟩, ⟨149, false, (27055378927/50000000000)⟩, ⟨345, false, (46909/100000)⟩, ⟨289, false, (875981/1000000)⟩, ⟨249, false, (875981/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨15, false, (325280997743/500000000000)⟩, ⟨49, false, (418888077819/500000000000)⟩, ⟨14, false, (374933/500000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (393401350097/1000000000000)⟩, ⟨35, false, (867571/1000000)⟩, ⟨28, false, (354782865959/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (53091/100000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (53091/100000)⟩, ⟨34, true, (14206378709/50000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (43727010897/250000000000)⟩, ⟨24, true, (81111922181/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 23, 29, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 42, 45, 48, 50, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.polynomial 46, [67, 18, 66, 0, 22], ⟨358, true, (13589/100000)⟩⟩, ⟨.polynomial 47, [85, 5, 11, 71, 46], ⟨124, true, (132131/250000)⟩⟩, ⟨.polynomial 77, [82, 33, 12, 70, 28], ⟨48, true, (230903/1000000)⟩⟩, ⟨.polynomial 78, [83, 65, 80, 9, 18], ⟨346, true, (933/10000)⟩⟩, ⟨.polynomial 69, [15, 68, 81, 9, 50], ⟨456, true, (96493/1000000)⟩⟩, ⟨.polynomial 49, [82, 24, 81, 67, 20], ⟨469, true, (126413/1000000)⟩⟩, ⟨.polynomial 70, [8, 37, 4, 74, 32], ⟨248, true, (61923/500000)⟩⟩, ⟨.polynomial 9, [86, 37, 15, 73, 31], ⟨56, true, (257951/1000000)⟩⟩]
def state37 : List Endpoint := [⟨56, true, (257951/1000000)⟩, ⟨248, true, (61923/500000)⟩, ⟨469, true, (126413/1000000)⟩, ⟨456, true, (96493/1000000)⟩, ⟨346, true, (933/10000)⟩, ⟨48, true, (230903/1000000)⟩, ⟨124, true, (132131/250000)⟩, ⟨358, true, (13589/100000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 50, [87, 25, 82, 74, 29], ⟨359, true, (196739/1000000)⟩⟩, ⟨.polynomial 51, [19, 68, 17, 72, 34], ⟨17, true, (153243/1000000)⟩⟩, ⟨.polynomial 12, [86, 63, 82, 4, 46], ⟨479, true, (30843/250000)⟩⟩, ⟨.polynomial 54, [78, 88, 41, 91, 77, 21, 58], ⟨136, true, (53441/200000)⟩⟩, ⟨.polynomial 55, [78, 88, 29, 92, 3, 89, 59], ⟨369, true, (170481/1000000)⟩⟩, ⟨.polynomial 13, [65, 23, 42, 90, 68, 10, 58], ⟨168, true, (17491/100000)⟩⟩, ⟨.polynomial 15, [91, 49, 76, 93, 48, 80, 54], ⟨67, true, (219753/1000000)⟩⟩, ⟨.polynomial 56, [16, 79, 81, 13, 38, 20, 41], ⟨256, true, (145779/1000000)⟩⟩]
def state38 : List Endpoint := [⟨256, true, (145779/1000000)⟩, ⟨67, true, (219753/1000000)⟩, ⟨168, true, (17491/100000)⟩, ⟨369, true, (170481/1000000)⟩, ⟨136, true, (53441/200000)⟩, ⟨479, true, (30843/250000)⟩, ⟨17, true, (153243/1000000)⟩, ⟨359, true, (196739/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 16, [69, 14, 85, 80, 48, 79, 55], ⟨267, true, (167281/1000000)⟩⟩, ⟨.polynomial 18, [100, 6, 92, 87, 31, 82, 62], ⟨257, true, (57983/500000)⟩⟩, ⟨.polynomial 71, [97, 74, 84, 8, 46, 77, 39], ⟨137, true, (556/3125)⟩⟩, ⟨.polynomial 58, [16, 73, 22, 9, 52, 82, 64], ⟨178, true, (134419/1000000)⟩⟩, ⟨.polynomial 59, [31, 73, 85, 5, 94, 82, 65], ⟨567, true, (20967/200000)⟩⟩, ⟨.polynomial 60, [100, 74, 96, 8, 34, 38, 57], ⟨357, true, (86377/500000)⟩⟩, ⟨.polynomial 72, [102, 2, 32, 34, 49, 82, 48], ⟨78, true, (287351/1000000)⟩⟩, ⟨.polynomial 82, [33, 76, 87, 95, 100, 77, 61], ⟨479, true, (6199/50000)⟩⟩]
def state39 : List Endpoint := [⟨479, true, (6199/50000)⟩, ⟨78, true, (287351/1000000)⟩, ⟨357, true, (86377/500000)⟩, ⟨567, true, (20967/200000)⟩, ⟨178, true, (134419/1000000)⟩, ⟨137, true, (556/3125)⟩, ⟨257, true, (57983/500000)⟩, ⟨267, true, (167281/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨479, true, (6199/50000)⟩, ⟨78, true, (287351/1000000)⟩, ⟨357, true, (86377/500000)⟩, ⟨567, true, (20967/200000)⟩, ⟨178, true, (134419/1000000)⟩, ⟨137, true, (556/3125)⟩, ⟨257, true, (57983/500000)⟩, ⟨267, true, (167281/1000000)⟩, ⟨256, true, (145779/1000000)⟩, ⟨67, true, (219753/1000000)⟩, ⟨168, true, (17491/100000)⟩, ⟨136, true, (53441/200000)⟩, ⟨17, true, (153243/1000000)⟩, ⟨56, true, (257951/1000000)⟩, ⟨248, true, (61923/500000)⟩, ⟨456, true, (96493/1000000)⟩, ⟨346, true, (933/10000)⟩, ⟨358, true, (13589/100000)⟩, ⟨138, true, (108743/1000000)⟩, ⟨235, true, (157169/1000000)⟩, ⟨234, true, (46989/500000)⟩, ⟨145, true, (66479/200000)⟩, ⟨289, true, (113057/250000)⟩, ⟨67, false, (207657/500000)⟩, ⟨14, true, (282853/500000)⟩, ⟨37, true, (339779/1000000)⟩, ⟨47, false, (300657/500000)⟩, ⟨16, true, (189853/500000)⟩, ⟨367, true, (26609/200000)⟩, ⟨29, true, (10619/100000)⟩, ⟨16, false, (281933/500000)⟩, ⟨149, false, (27055378927/50000000000)⟩, ⟨345, false, (46909/100000)⟩, ⟨289, false, (875981/1000000)⟩, ⟨249, false, (875981/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨15, false, (325280997743/500000000000)⟩, ⟨49, false, (418888077819/500000000000)⟩, ⟨14, false, (374933/500000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (393401350097/1000000000000)⟩, ⟨35, false, (867571/1000000)⟩, ⟨28, false, (354782865959/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (53091/100000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (53091/100000)⟩, ⟨34, true, (14206378709/50000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (43727010897/250000000000)⟩, ⟨24, true, (81111922181/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 16, 17, 19, 20, 23, 24, 25, 26, 29, 31, 33, 34, 37, 39, 40, 44, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 20, [69, 13, 15], ⟨45, true, (111861/250000)⟩⟩, ⟨.polynomial 22, [70, 10, 55], ⟨47, true, (405753/1000000)⟩⟩, ⟨.polynomial 61, [69, 14, 53], ⟨15, true, (339243/1000000)⟩⟩, ⟨.polynomial 24, [12, 67, 48], ⟨69, true, (405753/1000000)⟩⟩, ⟨.polynomial 73, [5, 68, 47], ⟨89, true, (473351/1000000)⟩⟩, ⟨.polynomial 25, [39, 66, 5], ⟨247, false, (659001/1000000)⟩⟩, ⟨.polynomial 26, [12, 67, 55], ⟨259, true, (150983/500000)⟩⟩, ⟨.polynomial 79, [14, 68, 52], ⟨269, true, (353281/1000000)⟩⟩]
def state40 : List Endpoint := [⟨269, true, (353281/1000000)⟩, ⟨259, true, (150983/500000)⟩, ⟨247, false, (659001/1000000)⟩, ⟨89, true, (473351/1000000)⟩, ⟨69, true, (405753/1000000)⟩, ⟨15, true, (339243/1000000)⟩, ⟨47, true, (405753/1000000)⟩, ⟨45, true, (111861/250000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 74, [24, 66, 23], ⟨345, true, (282793/1000000)⟩⟩, ⟨.polynomial 62, [25, 20, 65], ⟨134, true, (90701/200000)⟩⟩, ⟨.polynomial 80, [26, 38, 64], ⟨347, true, (63869/200000)⟩⟩, ⟨.polynomial 28, [67, 64, 21], ⟨148, true, (36091/100000)⟩⟩, ⟨.polynomial 29, [67, 12, 58], ⟨149, true, (15499/50000)⟩⟩, ⟨.polynomial 63, [64, 16, 61], ⟨156, true, (58167/200000)⟩⟩, ⟨.polynomial 75, [18, 60, 57], ⟨189, true, (320419/1000000)⟩⟩, ⟨.polynomial 65, [40, 38], ⟨36, true, (50459/250000)⟩⟩]
def state41 : List Endpoint := [⟨36, true, (50459/250000)⟩, ⟨189, true, (320419/1000000)⟩, ⟨156, true, (58167/200000)⟩, ⟨149, true, (15499/50000)⟩, ⟨148, true, (36091/100000)⟩, ⟨347, true, (63869/200000)⟩, ⟨134, true, (90701/200000)⟩, ⟨345, true, (282793/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 32, [13], ⟨13, true, (339243/1000000)⟩⟩, ⟨.polynomial 33, [38], ⟨134, false, (133521/200000)⟩⟩, ⟨.polynomial 33, [8], ⟨145, false, (109299/200000)⟩⟩, ⟨.polynomial 34, [10], ⟨135, false, (717207/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [59, 35, 33, 89, 97, 40, 39], ⟨236, true, (51007/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 3,1, false⟩, [59, 77, 48, 90, 4, 3], ⟨136, false, (14373/31250)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 4,5, false⟩, [60, 78, 49, 91, 21, 43], ⟨456, true, (96717/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 5,1, true⟩, [61, 79, 50, 92, 59, 4], ⟨156, false, (258591/500000)⟩⟩]
def state42 : List Endpoint := [⟨156, false, (258591/500000)⟩, ⟨456, true, (96717/1000000)⟩, ⟨136, false, (14373/31250)⟩, ⟨236, true, (51007/500000)⟩, ⟨135, false, (717207/1000000)⟩, ⟨145, false, (109299/200000)⟩, ⟨134, false, (133521/200000)⟩, ⟨13, true, (339243/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(0,4,7), 6, 0,5, false⟩, [50, 78, 33, 93, 63, 91], ⟨56, false, (57773/125000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 3,4, false⟩, [51, 79, 34, 94, 97, 14], ⟨346, true, (93333/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 4,9, false⟩, [52, 80, 35, 95, 94, 26], ⟨469, true, (126509/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 0,9, false⟩, [64, 0, 23, 96, 64], ⟨69, false, (154567/250000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,4, false⟩, [65, 1, 24, 97, 104, 90], ⟨246, true, (3173/31250)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,8, false⟩, [66, 29, 93, 27, 102, 43, 51], ⟨278, true, (135203/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,6, false⟩, [66, 81, 42, 97, 14, 88, 41], ⟨367, true, (133461/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [3, 76, 95, 40, 30, 8, 88], ⟨457, true, (73437/500000)⟩⟩]
def state43 : List Endpoint := [⟨457, true, (73437/500000)⟩, ⟨367, true, (133461/1000000)⟩, ⟨278, true, (135203/500000)⟩, ⟨246, true, (3173/31250)⟩, ⟨69, false, (154567/250000)⟩, ⟨469, true, (126509/1000000)⟩, ⟨346, true, (93333/1000000)⟩, ⟨56, false, (57773/125000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [67, 9, 40, 3, 95, 92, 49], ⟨368, true, (99311/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [27, 87, 40, 4, 26, 90, 82], ⟨569, true, (122489/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [66, 11, 92, 8, 17, 58, 31], ⟨16, true, (19207/50000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,4, true⟩, [15, 86, 40, 37, 107, 74, 73], ⟨47, false, (300469/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [17, 87, 91, 4, 112, 111, 110], ⟨27, true, (59359/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [18, 88, 92, 5, 109, 108, 20], ⟨37, true, (42617/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [19, 89, 93, 6, 62, 35], ⟨17, true, (77/500)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,8, false⟩, [15, 87, 42, 90, 56, 57, 6], ⟨378, true, (539/5000)⟩⟩]
def state44 : List Endpoint := [⟨378, true, (539/5000)⟩, ⟨17, true, (77/500)⟩, ⟨37, true, (42617/125000)⟩, ⟨27, true, (59359/500000)⟩, ⟨47, false, (300469/500000)⟩, ⟨16, true, (19207/50000)⟩, ⟨569, true, (122489/1000000)⟩, ⟨368, true, (99311/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨378, true, (539/5000)⟩, ⟨17, true, (77/500)⟩, ⟨37, true, (42617/125000)⟩, ⟨27, true, (59359/500000)⟩, ⟨47, false, (300469/500000)⟩, ⟨16, true, (19207/50000)⟩, ⟨569, true, (122489/1000000)⟩, ⟨368, true, (99311/1000000)⟩, ⟨457, true, (73437/500000)⟩, ⟨367, true, (133461/1000000)⟩, ⟨278, true, (135203/500000)⟩, ⟨69, false, (154567/250000)⟩, ⟨469, true, (126509/1000000)⟩, ⟨346, true, (93333/1000000)⟩, ⟨56, false, (57773/125000)⟩, ⟨456, true, (96717/1000000)⟩, ⟨136, false, (14373/31250)⟩, ⟨236, true, (51007/500000)⟩, ⟨135, false, (717207/1000000)⟩, ⟨145, false, (109299/200000)⟩, ⟨134, false, (133521/200000)⟩, ⟨13, true, (339243/1000000)⟩, ⟨36, true, (50459/250000)⟩, ⟨189, true, (320419/1000000)⟩, ⟨156, true, (58167/200000)⟩, ⟨149, true, (15499/50000)⟩, ⟨148, true, (36091/100000)⟩, ⟨269, true, (353281/1000000)⟩, ⟨89, true, (473351/1000000)⟩, ⟨47, true, (405753/1000000)⟩, ⟨479, true, (6199/50000)⟩, ⟨357, true, (86377/500000)⟩, ⟨56, true, (257951/1000000)⟩, ⟨248, true, (61923/500000)⟩, ⟨358, true, (13589/100000)⟩, ⟨29, true, (10619/100000)⟩, ⟨16, false, (281933/500000)⟩, ⟨149, false, (27055378927/50000000000)⟩, ⟨345, false, (46909/100000)⟩, ⟨289, false, (875981/1000000)⟩, ⟨249, false, (875981/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨15, false, (325280997743/500000000000)⟩, ⟨49, false, (418888077819/500000000000)⟩, ⟨14, false, (374933/500000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (393401350097/1000000000000)⟩, ⟨35, false, (867571/1000000)⟩, ⟨28, false, (354782865959/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (53091/100000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (53091/100000)⟩, ⟨34, true, (14206378709/50000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (43727010897/250000000000)⟩, ⟨24, true, (81111922181/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 32, 35, 38, 40, 42, 53, 54, 57, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 117] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 67, [75, 32, 15], ⟨45, true, (111917/250000)⟩⟩, ⟨.polynomial 0, [76, 6, 63], ⟨14, true, (28507/50000)⟩⟩, ⟨.polynomial 36, [6, 77, 62], ⟨67, false, (207469/500000)⟩⟩, ⟨.polynomial 37, [76, 4, 60], ⟨15, true, (17/50)⟩⟩, ⟨.polynomial 40, [14, 71, 53], ⟨289, true, (228203/500000)⟩⟩, ⟨.polynomial 76, [18, 14, 65], ⟨347, true, (159897/500000)⟩⟩, ⟨.polynomial 41, [14, 67, 63], ⟨145, true, (166437/500000)⟩⟩, ⟨.polynomial 43, [66, 19, 57], ⟨489, true, (312509/1000000)⟩⟩]
def state45 : List Endpoint := [⟨489, true, (312509/1000000)⟩, ⟨145, true, (166437/500000)⟩, ⟨347, true, (159897/500000)⟩, ⟨289, true, (228203/500000)⟩, ⟨15, true, (17/50)⟩, ⟨67, false, (207469/500000)⟩, ⟨14, true, (28507/50000)⟩, ⟨45, true, (111917/250000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 45, [90, 3, 43, 77, 56], ⟨239, true, (73737/500000)⟩⟩, ⟨.polynomial 81, [78, 77, 0, 42, 48], ⟨234, true, (94529/1000000)⟩⟩, ⟨.polynomial 4, [92, 44, 87, 79, 56], ⟨235, true, (157631/1000000)⟩⟩, ⟨.polynomial 68, [32, 45, 87, 76, 58], ⟨138, true, (110047/1000000)⟩⟩, ⟨.polynomial 46, [77, 19, 76, 0, 28], ⟨358, true, (136887/1000000)⟩⟩, ⟨.polynomial 47, [94, 38, 11, 81, 56], ⟨124, true, (532317/1000000)⟩⟩, ⟨.polynomial 77, [92, 40, 12, 80, 34], ⟨48, true, (233023/1000000)⟩⟩, ⟨.polynomial 78, [93, 75, 90, 9, 19], ⟨346, true, (93461/1000000)⟩⟩]
def state46 : List Endpoint := [⟨346, true, (93461/1000000)⟩, ⟨48, true, (233023/1000000)⟩, ⟨124, true, (532317/1000000)⟩, ⟨358, true, (136887/1000000)⟩, ⟨138, true, (110047/1000000)⟩, ⟨235, true, (157631/1000000)⟩, ⟨234, true, (94529/1000000)⟩, ⟨239, true, (73737/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 69, [15, 78, 91, 9, 60], ⟨456, true, (24201/250000)⟩⟩, ⟨.polynomial 9, [94, 41, 13, 81, 35], ⟨56, true, (259377/1000000)⟩⟩, ⟨.polynomial 50, [95, 24, 90, 82, 32], ⟨359, true, (98421/500000)⟩⟩, ⟨.polynomial 51, [17, 76, 15, 80, 38], ⟨17, true, (154883/1000000)⟩⟩, ⟨.polynomial 54, [85, 95, 44, 98, 84, 18, 65], ⟨136, true, (134081/500000)⟩⟩, ⟨.polynomial 55, [85, 95, 27, 99, 2, 96, 66], ⟨369, true, (42627/250000)⟩⟩, ⟨.polynomial 13, [72, 20, 45, 97, 75, 7, 65], ⟨168, true, (176461/1000000)⟩⟩, ⟨.polynomial 15, [98, 54, 83, 100, 52, 87, 61], ⟨67, true, (54987/250000)⟩⟩]
def state47 : List Endpoint := [⟨67, true, (54987/250000)⟩, ⟨168, true, (176461/1000000)⟩, ⟨369, true, (42627/250000)⟩, ⟨136, true, (134081/500000)⟩, ⟨17, true, (154883/1000000)⟩, ⟨359, true, (98421/500000)⟩, ⟨56, true, (259377/1000000)⟩, ⟨456, true, (24201/250000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 56, [13, 86, 88, 10, 41, 17, 44], ⟨256, true, (146977/1000000)⟩⟩, ⟨.polynomial 16, [76, 11, 92, 87, 52, 86, 62], ⟨267, true, (168191/1000000)⟩⟩, ⟨.polynomial 18, [106, 56, 99, 94, 29, 89, 69], ⟨257, true, (58051/500000)⟩⟩, ⟨.polynomial 71, [104, 81, 91, 7, 49, 84, 41], ⟨137, true, (178607/1000000)⟩⟩, ⟨.polynomial 58, [13, 80, 20, 8, 56, 89, 71], ⟨178, true, (34047/250000)⟩⟩, ⟨.polynomial 59, [28, 80, 92, 5, 101, 89, 72], ⟨567, true, (52541/500000)⟩⟩, ⟨.polynomial 60, [107, 81, 103, 8, 32, 36, 41], ⟨357, true, (43263/250000)⟩⟩, ⟨.polynomial 72, [109, 2, 29, 31, 52, 89, 51], ⟨78, true, (72949/250000)⟩⟩]
def state48 : List Endpoint := [⟨78, true, (72949/250000)⟩, ⟨357, true, (43263/250000)⟩, ⟨567, true, (52541/500000)⟩, ⟨178, true, (34047/250000)⟩, ⟨137, true, (178607/1000000)⟩, ⟨257, true, (58051/500000)⟩, ⟨267, true, (168191/1000000)⟩, ⟨256, true, (146977/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨78, true, (72949/250000)⟩, ⟨357, true, (43263/250000)⟩, ⟨567, true, (52541/500000)⟩, ⟨178, true, (34047/250000)⟩, ⟨137, true, (178607/1000000)⟩, ⟨257, true, (58051/500000)⟩, ⟨267, true, (168191/1000000)⟩, ⟨256, true, (146977/1000000)⟩, ⟨67, true, (54987/250000)⟩, ⟨168, true, (176461/1000000)⟩, ⟨136, true, (134081/500000)⟩, ⟨17, true, (154883/1000000)⟩, ⟨56, true, (259377/1000000)⟩, ⟨456, true, (24201/250000)⟩, ⟨346, true, (93461/1000000)⟩, ⟨358, true, (136887/1000000)⟩, ⟨138, true, (110047/1000000)⟩, ⟨235, true, (157631/1000000)⟩, ⟨234, true, (94529/1000000)⟩, ⟨145, true, (166437/500000)⟩, ⟨67, false, (207469/500000)⟩, ⟨14, true, (28507/50000)⟩, ⟨37, true, (42617/125000)⟩, ⟨47, false, (300469/500000)⟩, ⟨16, true, (19207/50000)⟩, ⟨367, true, (133461/1000000)⟩, ⟨16, false, (281933/500000)⟩, ⟨149, false, (27055378927/50000000000)⟩, ⟨345, false, (46909/100000)⟩, ⟨249, false, (875981/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨15, false, (325280997743/500000000000)⟩, ⟨49, false, (418888077819/500000000000)⟩, ⟨14, false, (374933/500000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (393401350097/1000000000000)⟩, ⟨35, false, (867571/1000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (53091/100000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (53091/100000)⟩, ⟨34, true, (14206378709/50000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (43727010897/250000000000)⟩, ⟨24, true, (81111922181/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 15, 16, 19, 20, 21, 22, 25, 29, 30, 34, 36, 37, 41, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.polynomial 82, [21, 39, 50, 58, 63, 40, 26], ⟨479, true, (15589/125000)⟩⟩, ⟨.polynomial 20, [64, 13, 14], ⟨45, true, (449181/1000000)⟩⟩, ⟨.polynomial 22, [65, 10, 50], ⟨47, true, (101487/250000)⟩⟩, ⟨.polynomial 61, [64, 14, 48], ⟨15, true, (340883/1000000)⟩⟩, ⟨.polynomial 24, [12, 62, 43], ⟨69, true, (101487/250000)⟩⟩, ⟨.polynomial 73, [5, 63, 42], ⟨89, true, (119449/250000)⟩⟩, ⟨.polynomial 25, [35, 61, 5], ⟨247, false, (658269/1000000)⟩⟩, ⟨.polynomial 26, [12, 62, 50], ⟨259, true, (151051/500000)⟩⟩]
def state49 : List Endpoint := [⟨259, true, (151051/500000)⟩, ⟨247, false, (658269/1000000)⟩, ⟨89, true, (119449/250000)⟩, ⟨69, true, (101487/250000)⟩, ⟨15, true, (340883/1000000)⟩, ⟨47, true, (101487/250000)⟩, ⟨45, true, (449181/1000000)⟩, ⟨479, true, (15589/125000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 79, [14, 63, 47], ⟨269, true, (354191/1000000)⟩⟩, ⟨.polynomial 74, [23, 61, 22], ⟨345, true, (56653/200000)⟩⟩, ⟨.polynomial 62, [24, 20, 60], ⟨134, true, (454623/1000000)⟩⟩, ⟨.polynomial 80, [25, 36, 59], ⟨347, true, (159961/500000)⟩⟩, ⟨.polynomial 28, [62, 59, 21], ⟨148, true, (362461/1000000)⟩⟩, ⟨.polynomial 29, [62, 12, 53], ⟨149, true, (38839/125000)⟩⟩, ⟨.polynomial 63, [59, 16, 56], ⟨156, true, (145541/500000)⟩⟩, ⟨.polynomial 75, [18, 55, 52], ⟨189, true, (80547/250000)⟩⟩]
def state50 : List Endpoint := [⟨189, true, (80547/250000)⟩, ⟨156, true, (145541/500000)⟩, ⟨149, true, (38839/125000)⟩, ⟨148, true, (362461/1000000)⟩, ⟨347, true, (159961/500000)⟩, ⟨134, true, (454623/1000000)⟩, ⟨345, true, (56653/200000)⟩, ⟨269, true, (354191/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 65, [38, 36], ⟨36, true, (202649/1000000)⟩⟩, ⟨.polynomial 32, [13], ⟨13, true, (340883/1000000)⟩⟩, ⟨.polynomial 33, [37], ⟨134, false, (333563/500000)⟩⟩, ⟨.polynomial 33, [8], ⟨145, false, (545377/1000000)⟩⟩, ⟨.polynomial 34, [10], ⟨135, false, (143347/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [55, 34, 33, 84, 91, 39, 38], ⟨236, true, (20457/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 3,1, false⟩, [55, 72, 46, 85, 4, 3], ⟨136, false, (459373/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 4,5, false⟩, [56, 73, 47, 86, 21, 42], ⟨456, true, (3031/31250)⟩⟩]
def state51 : List Endpoint := [⟨456, true, (3031/31250)⟩, ⟨136, false, (459373/1000000)⟩, ⟨236, true, (20457/200000)⟩, ⟨135, false, (143347/200000)⟩, ⟨145, false, (545377/1000000)⟩, ⟨134, false, (333563/500000)⟩, ⟨13, true, (340883/1000000)⟩, ⟨36, true, (202649/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(0,4,1), 6, 5,1, true⟩, [57, 74, 48, 87, 55, 4], ⟨156, false, (257997/500000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 0,5, false⟩, [48, 73, 33, 88, 59, 86], ⟨56, false, (231021/500000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 3,4, false⟩, [49, 74, 34, 89, 92, 14], ⟨346, true, (93481/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 4,9, false⟩, [50, 75, 35, 90, 89, 26], ⟨469, true, (63351/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 0,9, false⟩, [60, 0, 23, 91, 60], ⟨69, false, (24723/40000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,4, false⟩, [61, 1, 24, 92, 98, 85], ⟨246, true, (101573/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,6, false⟩, [61, 75, 41, 91, 13, 82, 40], ⟨367, true, (66857/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [2, 70, 89, 39, 29, 7, 82], ⟨457, true, (73597/500000)⟩⟩]
def state52 : List Endpoint := [⟨457, true, (73597/500000)⟩, ⟨367, true, (66857/500000)⟩, ⟨246, true, (101573/1000000)⟩, ⟨69, false, (24723/40000)⟩, ⟨469, true, (63351/500000)⟩, ⟨346, true, (93481/1000000)⟩, ⟨56, false, (231021/500000)⟩, ⟨156, false, (257997/500000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [62, 8, 39, 2, 89, 86, 47], ⟨368, true, (4973/50000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [26, 81, 39, 3, 25, 84, 76], ⟨569, true, (122541/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [62, 10, 86, 7, 16, 55, 30], ⟨16, true, (193167/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,4, true⟩, [14, 80, 39, 36, 101, 69, 68], ⟨47, false, (300391/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [16, 81, 85, 4, 105, 104, 103], ⟨27, true, (118771/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [17, 82, 86, 5, 103, 102, 19], ⟨37, true, (341527/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [18, 83, 87, 6, 59, 34], ⟨17, true, (155351/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,8, false⟩, [14, 81, 41, 84, 54, 55, 6], ⟨378, true, (108361/1000000)⟩⟩]
def state53 : List Endpoint := [⟨378, true, (108361/1000000)⟩, ⟨17, true, (155351/1000000)⟩, ⟨37, true, (341527/1000000)⟩, ⟨27, true, (118771/1000000)⟩, ⟨47, false, (300391/500000)⟩, ⟨16, true, (193167/500000)⟩, ⟨569, true, (122541/1000000)⟩, ⟨368, true, (4973/50000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨378, true, (108361/1000000)⟩, ⟨17, true, (155351/1000000)⟩, ⟨37, true, (341527/1000000)⟩, ⟨27, true, (118771/1000000)⟩, ⟨47, false, (300391/500000)⟩, ⟨16, true, (193167/500000)⟩, ⟨569, true, (122541/1000000)⟩, ⟨368, true, (4973/50000)⟩, ⟨457, true, (73597/500000)⟩, ⟨367, true, (66857/500000)⟩, ⟨69, false, (24723/40000)⟩, ⟨469, true, (63351/500000)⟩, ⟨346, true, (93481/1000000)⟩, ⟨56, false, (231021/500000)⟩, ⟨456, true, (3031/31250)⟩, ⟨136, false, (459373/1000000)⟩, ⟨236, true, (20457/200000)⟩, ⟨135, false, (143347/200000)⟩, ⟨145, false, (545377/1000000)⟩, ⟨134, false, (333563/500000)⟩, ⟨13, true, (340883/1000000)⟩, ⟨36, true, (202649/1000000)⟩, ⟨189, true, (80547/250000)⟩, ⟨156, true, (145541/500000)⟩, ⟨149, true, (38839/125000)⟩, ⟨148, true, (362461/1000000)⟩, ⟨269, true, (354191/1000000)⟩, ⟨89, true, (119449/250000)⟩, ⟨47, true, (101487/250000)⟩, ⟨479, true, (15589/125000)⟩, ⟨357, true, (43263/250000)⟩, ⟨56, true, (259377/1000000)⟩, ⟨358, true, (136887/1000000)⟩, ⟨16, false, (281933/500000)⟩, ⟨149, false, (27055378927/50000000000)⟩, ⟨345, false, (46909/100000)⟩, ⟨249, false, (875981/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨15, false, (325280997743/500000000000)⟩, ⟨49, false, (418888077819/500000000000)⟩, ⟨14, false, (374933/500000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (393401350097/1000000000000)⟩, ⟨35, false, (867571/1000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (53091/100000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (53091/100000)⟩, ⟨34, true, (14206378709/50000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (43727010897/250000000000)⟩, ⟨24, true, (81111922181/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 31, 34, 37, 39, 41, 52, 55, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.polynomial 67, [70, 31, 14], ⟨45, true, (449369/1000000)⟩⟩, ⟨.polynomial 0, [71, 6, 58], ⟨14, true, (286167/500000)⟩⟩, ⟨.polynomial 36, [6, 72, 57], ⟨67, false, (207391/500000)⟩⟩, ⟨.polynomial 37, [71, 4, 55], ⟨15, true, (341351/1000000)⟩⟩, ⟨.polynomial 76, [16, 13, 59], ⟨347, true, (64039/200000)⟩⟩, ⟨.polynomial 41, [13, 61, 57], ⟨145, true, (166597/500000)⟩⟩, ⟨.polynomial 43, [60, 17, 51], ⟨489, true, (156351/500000)⟩⟩, ⟨.polynomial 4, [84, 39, 79, 71, 49], ⟨235, true, (157867/1000000)⟩⟩]
def state54 : List Endpoint := [⟨235, true, (157867/1000000)⟩, ⟨489, true, (156351/500000)⟩, ⟨145, true, (166597/500000)⟩, ⟨347, true, (64039/200000)⟩, ⟨15, true, (341351/1000000)⟩, ⟨67, false, (207391/500000)⟩, ⟨14, true, (286167/500000)⟩, ⟨45, true, (449369/1000000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 68, [28, 40, 79, 68, 51], ⟨138, true, (13837/125000)⟩⟩, ⟨.polynomial 46, [69, 16, 68, 0, 24], ⟨358, true, (137359/1000000)⟩⟩, ⟨.polynomial 47, [86, 34, 8, 73, 49], ⟨124, true, (534277/1000000)⟩⟩, ⟨.polynomial 77, [84, 36, 9, 72, 30], ⟨48, true, (234157/1000000)⟩⟩, ⟨.polynomial 78, [85, 67, 82, 7, 16], ⟨346, true, (23387/250000)⟩⟩, ⟨.polynomial 69, [12, 70, 83, 7, 53], ⟨456, true, (19411/200000)⟩⟩, ⟨.polynomial 9, [86, 37, 10, 73, 31], ⟨56, true, (129953/500000)⟩⟩, ⟨.polynomial 50, [87, 21, 82, 74, 28], ⟨359, true, (196963/1000000)⟩⟩]
def state55 : List Endpoint := [⟨359, true, (196963/1000000)⟩, ⟨56, true, (129953/500000)⟩, ⟨456, true, (19411/200000)⟩, ⟨346, true, (23387/250000)⟩, ⟨48, true, (234157/1000000)⟩, ⟨124, true, (534277/1000000)⟩, ⟨358, true, (137359/1000000)⟩, ⟨138, true, (13837/125000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 51, [14, 68, 12, 72, 34], ⟨17, true, (31161/200000)⟩⟩, ⟨.polynomial 54, [77, 87, 40, 90, 76, 15, 58], ⟨136, true, (268559/1000000)⟩⟩, ⟨.polynomial 55, [77, 87, 24, 91, 2, 88, 59], ⟨369, true, (85273/500000)⟩⟩, ⟨.polynomial 13, [64, 17, 41, 89, 67, 7, 58], ⟨168, true, (177279/1000000)⟩⟩, ⟨.polynomial 15, [90, 50, 75, 92, 48, 79, 55], ⟨67, true, (110023/500000)⟩⟩, ⟨.polynomial 56, [13, 78, 80, 10, 37, 15, 40], ⟨256, true, (147573/1000000)⟩⟩, ⟨.polynomial 16, [68, 11, 84, 79, 48, 78, 56], ⟨267, true, (42171/250000)⟩⟩, ⟨.polynomial 18, [98, 52, 91, 86, 26, 81, 62], ⟨257, true, (116261/1000000)⟩⟩]
def state56 : List Endpoint := [⟨257, true, (116261/1000000)⟩, ⟨267, true, (42171/250000)⟩, ⟨256, true, (147573/1000000)⟩, ⟨67, true, (110023/500000)⟩, ⟨168, true, (177279/1000000)⟩, ⟨369, true, (85273/500000)⟩, ⟨136, true, (268559/1000000)⟩, ⟨17, true, (31161/200000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 71, [96, 73, 83, 7, 45, 76, 37], ⟨137, true, (179011/1000000)⟩⟩, ⟨.polynomial 58, [13, 72, 18, 8, 52, 81, 64], ⟨178, true, (137187/1000000)⟩⟩, ⟨.polynomial 59, [25, 72, 84, 5, 93, 81, 65], ⟨567, true, (105281/1000000)⟩⟩, ⟨.polynomial 60, [99, 73, 95, 8, 29, 33, 37], ⟨357, true, (86629/500000)⟩⟩, ⟨.polynomial 72, [101, 2, 26, 28, 48, 81, 47], ⟨78, true, (4593/15625)⟩⟩, ⟨.polynomial 82, [27, 75, 86, 94, 99, 76, 62], ⟨479, true, (62537/500000)⟩⟩, ⟨.polynomial 20, [100, 15, 16], ⟨45, true, (449961/1000000)⟩⟩, ⟨.polynomial 22, [101, 10, 86], ⟨47, true, (203023/500000)⟩⟩]
def state57 : List Endpoint := [⟨47, true, (203023/500000)⟩, ⟨45, true, (449961/1000000)⟩, ⟨479, true, (62537/500000)⟩, ⟨78, true, (4593/15625)⟩, ⟨357, true, (86629/500000)⟩, ⟨567, true, (105281/1000000)⟩, ⟨178, true, (137187/1000000)⟩, ⟨137, true, (179011/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨47, true, (203023/500000)⟩, ⟨45, true, (449961/1000000)⟩, ⟨479, true, (62537/500000)⟩, ⟨78, true, (4593/15625)⟩, ⟨357, true, (86629/500000)⟩, ⟨567, true, (105281/1000000)⟩, ⟨178, true, (137187/1000000)⟩, ⟨137, true, (179011/1000000)⟩, ⟨257, true, (116261/1000000)⟩, ⟨267, true, (42171/250000)⟩, ⟨256, true, (147573/1000000)⟩, ⟨67, true, (110023/500000)⟩, ⟨168, true, (177279/1000000)⟩, ⟨136, true, (268559/1000000)⟩, ⟨17, true, (31161/200000)⟩, ⟨56, true, (129953/500000)⟩, ⟨456, true, (19411/200000)⟩, ⟨346, true, (23387/250000)⟩, ⟨358, true, (137359/1000000)⟩, ⟨138, true, (13837/125000)⟩, ⟨145, true, (166597/500000)⟩, ⟨67, false, (207391/500000)⟩, ⟨14, true, (286167/500000)⟩, ⟨37, true, (341527/1000000)⟩, ⟨47, false, (300391/500000)⟩, ⟨16, true, (193167/500000)⟩, ⟨367, true, (66857/500000)⟩, ⟨16, false, (281933/500000)⟩, ⟨149, false, (27055378927/50000000000)⟩, ⟨345, false, (46909/100000)⟩, ⟨249, false, (875981/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨15, false, (325280997743/500000000000)⟩, ⟨49, false, (418888077819/500000000000)⟩, ⟨14, false, (374933/500000)⟩, ⟨45, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (53091/100000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (53091/100000)⟩, ⟨34, true, (14206378709/50000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (43727010897/250000000000)⟩, ⟨24, true, (81111922181/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 17, 18, 19, 22, 23, 26, 29, 30, 34, 36, 37, 41, 65, 66, 67, 68, 69, 70, 71, 72, 73, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.polynomial 61, [60, 14, 44], ⟨15, true, (68361/200000)⟩⟩, ⟨.polynomial 24, [12, 58, 39], ⟨69, true, (203023/500000)⟩⟩, ⟨.polynomial 73, [5, 59, 38], ⟨89, true, (29997/62500)⟩⟩, ⟨.polynomial 25, [33, 57, 5], ⟨247, false, (657907/1000000)⟩⟩, ⟨.polynomial 26, [12, 58, 46], ⟨259, true, (302261/1000000)⟩⟩, ⟨.polynomial 79, [14, 59, 43], ⟨269, true, (88671/250000)⟩⟩, ⟨.polynomial 74, [23, 57, 22], ⟨345, true, (283603/1000000)⟩⟩, ⟨.polynomial 62, [24, 20, 56], ⟨134, true, (455107/1000000)⟩⟩]
def state58 : List Endpoint := [⟨134, true, (455107/1000000)⟩, ⟨345, true, (283603/1000000)⟩, ⟨269, true, (88671/250000)⟩, ⟨259, true, (302261/1000000)⟩, ⟨247, false, (657907/1000000)⟩, ⟨89, true, (29997/62500)⟩, ⟨69, true, (203023/500000)⟩, ⟨15, true, (68361/200000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 80, [25, 34, 55], ⟨347, true, (160131/500000)⟩⟩, ⟨.polynomial 28, [58, 55, 21], ⟨148, true, (363279/1000000)⟩⟩, ⟨.polynomial 29, [58, 12, 49], ⟨149, true, (155537/500000)⟩⟩, ⟨.polynomial 63, [55, 16, 52], ⟨156, true, (291281/1000000)⟩⟩, ⟨.polynomial 75, [18, 51, 48], ⟨189, true, (323187/1000000)⟩⟩, ⟨.polynomial 65, [36, 34], ⟨36, true, (50763/250000)⟩⟩, ⟨.polynomial 32, [13], ⟨13, true, (68361/200000)⟩⟩, ⟨.polynomial 33, [35], ⟨134, false, (333403/500000)⟩⟩]
def state59 : List Endpoint := [⟨134, false, (333403/500000)⟩, ⟨13, true, (68361/200000)⟩, ⟨36, true, (50763/250000)⟩, ⟨189, true, (323187/1000000)⟩, ⟨156, true, (291281/1000000)⟩, ⟨149, true, (155537/500000)⟩, ⟨148, true, (363279/1000000)⟩, ⟨347, true, (160131/500000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 33, [8], ⟨145, false, (544893/1000000)⟩⟩, ⟨.polynomial 34, [10], ⟨135, false, (716397/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 4,5, false⟩, [52, 67, 43, 80, 19, 38], ⟨456, true, (12141/125000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 5,1, true⟩, [53, 68, 44, 81, 51, 2], ⟨156, false, (515437/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 0,5, false⟩, [44, 67, 31, 82, 55, 80], ⟨56, false, (461983/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 3,4, false⟩, [45, 68, 32, 83, 85, 12], ⟨346, true, (46779/500000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 4,9, false⟩, [46, 69, 33, 84, 83, 24], ⟨469, true, (126791/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 0,9, false⟩, [56, 0, 21, 85, 56], ⟨69, false, (308993/500000)⟩⟩]
def state60 : List Endpoint := [⟨69, false, (308993/500000)⟩, ⟨469, true, (126791/1000000)⟩, ⟨346, true, (46779/500000)⟩, ⟨56, false, (461983/1000000)⟩, ⟨156, false, (515437/1000000)⟩, ⟨456, true, (12141/125000)⟩, ⟨135, false, (716397/1000000)⟩, ⟨145, false, (544893/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(0,4,9), 6, 2,4, false⟩, [57, 1, 22, 86, 91, 79], ⟨246, true, (101591/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,6, false⟩, [57, 69, 39, 85, 11, 76, 38], ⟨367, true, (133829/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [2, 64, 83, 37, 27, 7, 76], ⟨457, true, (147339/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [58, 8, 37, 2, 83, 80, 45], ⟨368, true, (99531/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [24, 75, 37, 3, 23, 78, 70], ⟨569, true, (6129/50000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [58, 10, 80, 7, 14, 51, 28], ⟨16, true, (96877/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,4, true⟩, [12, 74, 37, 34, 94, 65, 64], ⟨47, false, (300339/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [14, 75, 79, 4, 98, 97, 96], ⟨27, true, (59397/500000)⟩⟩]
def state61 : List Endpoint := [⟨27, true, (59397/500000)⟩, ⟨47, false, (300339/500000)⟩, ⟨16, true, (96877/250000)⟩, ⟨569, true, (6129/50000)⟩, ⟨368, true, (99531/1000000)⟩, ⟨457, true, (147339/1000000)⟩, ⟨367, true, (133829/1000000)⟩, ⟨246, true, (101591/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [15, 76, 80, 5, 96, 95, 17], ⟨37, true, (341843/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [16, 77, 81, 6, 55, 32], ⟨17, true, (156021/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,8, false⟩, [14, 75, 39, 78, 52, 53, 6], ⟨378, true, (27159/250000)⟩⟩, ⟨.polynomial 67, [97, 50, 16], ⟨45, true, (225017/500000)⟩⟩, ⟨.polynomial 0, [98, 6, 85], ⟨14, true, (143377/250000)⟩⟩, ⟨.polynomial 36, [6, 99, 84], ⟨67, false, (207339/500000)⟩⟩, ⟨.polynomial 37, [98, 4, 82], ⟨15, true, (342021/1000000)⟩⟩, ⟨.polynomial 76, [17, 13, 86], ⟨347, true, (320387/1000000)⟩⟩]
def state62 : List Endpoint := [⟨347, true, (320387/1000000)⟩, ⟨15, true, (342021/1000000)⟩, ⟨67, false, (207339/500000)⟩, ⟨14, true, (143377/250000)⟩, ⟨45, true, (225017/500000)⟩, ⟨378, true, (27159/250000)⟩, ⟨17, true, (156021/1000000)⟩, ⟨37, true, (341843/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨347, true, (320387/1000000)⟩, ⟨15, true, (342021/1000000)⟩, ⟨67, false, (207339/500000)⟩, ⟨14, true, (143377/250000)⟩, ⟨45, true, (225017/500000)⟩, ⟨378, true, (27159/250000)⟩, ⟨37, true, (341843/1000000)⟩, ⟨27, true, (59397/500000)⟩, ⟨47, false, (300339/500000)⟩, ⟨16, true, (96877/250000)⟩, ⟨569, true, (6129/50000)⟩, ⟨457, true, (147339/1000000)⟩, ⟨367, true, (133829/1000000)⟩, ⟨69, false, (308993/500000)⟩, ⟨469, true, (126791/1000000)⟩, ⟨56, false, (461983/1000000)⟩, ⟨135, false, (716397/1000000)⟩, ⟨145, false, (544893/1000000)⟩, ⟨134, false, (333403/500000)⟩, ⟨13, true, (68361/200000)⟩, ⟨36, true, (50763/250000)⟩, ⟨189, true, (323187/1000000)⟩, ⟨156, true, (291281/1000000)⟩, ⟨149, true, (155537/500000)⟩, ⟨148, true, (363279/1000000)⟩, ⟨269, true, (88671/250000)⟩, ⟨89, true, (29997/62500)⟩, ⟨47, true, (203023/500000)⟩, ⟨479, true, (62537/500000)⟩, ⟨357, true, (86629/500000)⟩, ⟨16, false, (281933/500000)⟩, ⟨149, false, (27055378927/50000000000)⟩, ⟨345, false, (46909/100000)⟩, ⟨249, false, (875981/1000000)⟩, ⟨15, false, (325280997743/500000000000)⟩, ⟨49, false, (418888077819/500000000000)⟩, ⟨14, false, (374933/500000)⟩, ⟨45, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (53091/100000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (53091/100000)⟩, ⟨34, true, (14206378709/50000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (43727010897/250000000000)⟩, ⟨24, true, (81111922181/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 14, 16, 17, 19, 22, 23, 24, 25, 26, 27, 28, 29, 30, 34, 37, 40, 42, 44, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.polynomial 41, [11, 50, 46], ⟨145, true, (333339/1000000)⟩⟩, ⟨.polynomial 43, [49, 15, 40], ⟨489, true, (312791/1000000)⟩⟩, ⟨.polynomial 47, [71, 25, 5, 59, 37], ⟨124, true, (535319/1000000)⟩⟩, ⟨.polynomial 77, [69, 27, 6, 58, 21], ⟨48, true, (234781/1000000)⟩⟩, ⟨.polynomial 78, [70, 53, 68, 4, 12], ⟨346, true, (93593/1000000)⟩⟩, ⟨.polynomial 69, [9, 56, 69, 4, 41], ⟨456, true, (19431/200000)⟩⟩, ⟨.polynomial 9, [71, 28, 7, 59, 22], ⟨56, true, (260263/1000000)⟩⟩, ⟨.polynomial 50, [72, 17, 68, 60, 22], ⟨359, true, (197033/1000000)⟩⟩]
def state63 : List Endpoint := [⟨359, true, (197033/1000000)⟩, ⟨56, true, (260263/1000000)⟩, ⟨456, true, (19431/200000)⟩, ⟨346, true, (93593/1000000)⟩, ⟨48, true, (234781/1000000)⟩, ⟨124, true, (535319/1000000)⟩, ⟨489, true, (312791/1000000)⟩, ⟨145, true, (333339/1000000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 51, [11, 54, 9, 58, 25], ⟨17, true, (78129/500000)⟩⟩, ⟨.polynomial 54, [63, 73, 31, 75, 62, 12, 46], ⟨136, true, (268799/1000000)⟩⟩, ⟨.polynomial 55, [63, 73, 20, 76, 2, 74, 47], ⟨369, true, (170571/1000000)⟩⟩, ⟨.polynomial 13, [50, 14, 32, 75, 53, 7, 46], ⟨168, true, (2777/15625)⟩⟩, ⟨.polynomial 15, [76, 41, 61, 77, 39, 65, 44], ⟨67, true, (110053/500000)⟩⟩, ⟨.polynomial 16, [53, 10, 69, 64, 38, 63, 44], ⟨267, true, (42237/250000)⟩⟩, ⟨.polynomial 18, [82, 42, 76, 71, 21, 66, 49], ⟨257, true, (116339/1000000)⟩⟩, ⟨.polynomial 71, [80, 58, 68, 6, 35, 61, 30], ⟨137, true, (89603/500000)⟩⟩]
def state64 : List Endpoint := [⟨137, true, (89603/500000)⟩, ⟨257, true, (116339/1000000)⟩, ⟨267, true, (42237/250000)⟩, ⟨67, true, (110053/500000)⟩, ⟨168, true, (2777/15625)⟩, ⟨369, true, (170571/1000000)⟩, ⟨136, true, (268799/1000000)⟩, ⟨17, true, (78129/500000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 58, [12, 57, 14, 7, 42, 66, 51], ⟨178, true, (137681/1000000)⟩⟩, ⟨.polynomial 59, [21, 57, 69, 4, 78, 66, 52], ⟨567, true, (52681/500000)⟩⟩, ⟨.polynomial 60, [83, 58, 80, 7, 24, 28, 31], ⟨357, true, (17337/100000)⟩⟩, ⟨.polynomial 72, [85, 2, 22, 24, 38, 66, 37], ⟨78, true, (295117/1000000)⟩⟩, ⟨.polynomial 82, [23, 60, 71, 79, 84, 61, 50], ⟨479, true, (125267/1000000)⟩⟩, ⟨.polynomial 20, [85, 14, 15], ⟨45, true, (225209/500000)⟩⟩, ⟨.polynomial 22, [86, 9, 71], ⟨47, true, (203053/500000)⟩⟩, ⟨.polynomial 61, [85, 14, 69], ⟨15, true, (171129/500000)⟩⟩]
def state65 : List Endpoint := [⟨15, true, (171129/500000)⟩, ⟨47, true, (203053/500000)⟩, ⟨45, true, (225209/500000)⟩, ⟨479, true, (125267/1000000)⟩, ⟨78, true, (295117/1000000)⟩, ⟨357, true, (17337/100000)⟩, ⟨567, true, (52681/500000)⟩, ⟨178, true, (137681/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 24, [11, 83, 64], ⟨69, true, (203053/500000)⟩⟩, ⟨.polynomial 73, [5, 84, 63], ⟨89, true, (481117/1000000)⟩⟩, ⟨.polynomial 25, [59, 82, 5], ⟨247, false, (328857/500000)⟩⟩, ⟨.polynomial 26, [12, 83, 71], ⟨259, true, (302339/1000000)⟩⟩, ⟨.polynomial 74, [23, 81, 22], ⟨345, true, (70937/250000)⟩⟩, ⟨.polynomial 62, [24, 19, 80], ⟨134, true, (14231/31250)⟩⟩, ⟨.polynomial 80, [25, 42, 79], ⟨347, true, (160211/500000)⟩⟩, ⟨.polynomial 28, [82, 79, 19], ⟨148, true, (22733/62500)⟩⟩]
def state66 : List Endpoint := [⟨148, true, (22733/62500)⟩, ⟨347, true, (160211/500000)⟩, ⟨134, true, (14231/31250)⟩, ⟨345, true, (70937/250000)⟩, ⟨259, true, (302339/1000000)⟩, ⟨247, false, (328857/500000)⟩, ⟨89, true, (481117/1000000)⟩, ⟨69, true, (203053/500000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def kept67 : List Endpoint := [⟨148, true, (22733/62500)⟩, ⟨347, true, (160211/500000)⟩, ⟨134, true, (14231/31250)⟩, ⟨345, true, (70937/250000)⟩, ⟨259, true, (302339/1000000)⟩, ⟨247, false, (328857/500000)⟩, ⟨89, true, (481117/1000000)⟩, ⟨69, true, (203053/500000)⟩, ⟨15, true, (171129/500000)⟩, ⟨47, true, (203053/500000)⟩, ⟨45, true, (225209/500000)⟩, ⟨479, true, (125267/1000000)⟩, ⟨357, true, (17337/100000)⟩, ⟨567, true, (52681/500000)⟩, ⟨178, true, (137681/1000000)⟩, ⟨137, true, (89603/500000)⟩, ⟨267, true, (42237/250000)⟩, ⟨67, true, (110053/500000)⟩, ⟨136, true, (268799/1000000)⟩, ⟨17, true, (78129/500000)⟩, ⟨56, true, (260263/1000000)⟩, ⟨145, true, (333339/1000000)⟩, ⟨67, false, (207339/500000)⟩, ⟨14, true, (143377/250000)⟩, ⟨37, true, (341843/1000000)⟩, ⟨47, false, (300339/500000)⟩, ⟨16, true, (96877/250000)⟩, ⟨16, false, (281933/500000)⟩, ⟨345, false, (46909/100000)⟩, ⟨15, false, (325280997743/500000000000)⟩, ⟨49, false, (418888077819/500000000000)⟩, ⟨14, false, (374933/500000)⟩, ⟨45, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (53091/100000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (53091/100000)⟩, ⟨34, true, (14206378709/50000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (81111922181/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked67 : references state66 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 18, 19, 22, 23, 25, 31, 34, 35, 38, 40, 41, 62, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102] = some kept67 := by decide +kernel

def steps67 : List Step := [⟨.polynomial 63, [41, 13, 38], ⟨156, true, (145681/500000)⟩⟩, ⟨.polynomial 75, [15, 37, 34], ⟨189, true, (323681/1000000)⟩⟩, ⟨.polynomial 65, [26, 24], ⟨36, true, (8131/40000)⟩⟩, ⟨.polynomial 32, [11], ⟨13, true, (171129/500000)⟩⟩, ⟨.polynomial 33, [25], ⟨134, false, (666661/1000000)⟩⟩, ⟨.polynomial 33, [7], ⟨145, false, (17019/31250)⟩⟩, ⟨.polynomial 34, [9], ⟨135, false, (179063/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 4,5, false⟩, [38, 53, 33, 66, 17, 28], ⟨456, true, (97203/1000000)⟩⟩]
def state67 : List Endpoint := [⟨456, true, (97203/1000000)⟩, ⟨135, false, (179063/250000)⟩, ⟨145, false, (17019/31250)⟩, ⟨134, false, (666661/1000000)⟩, ⟨13, true, (171129/500000)⟩, ⟨36, true, (8131/40000)⟩, ⟨189, true, (323681/1000000)⟩, ⟨156, true, (145681/500000)⟩] ++ kept67
theorem checked67 : replayWithCorners facts clauses kept67 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.barycentric ⟨(0,4,7), 6, 0,5, false⟩, [33, 52, 25, 67, 40, 65], ⟨56, false, (461943/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 3,4, false⟩, [34, 53, 26, 68, 70, 10], ⟨346, true, (93599/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 4,9, false⟩, [35, 54, 27, 69, 68, 21], ⟨469, true, (126843/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 0,9, false⟩, [41, 0, 18, 70, 41], ⟨69, false, (308967/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,4, false⟩, [42, 1, 19, 71, 75, 64], ⟨246, true, (101601/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,6, false⟩, [42, 54, 32, 70, 10, 61, 31], ⟨367, true, (26779/200000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [2, 49, 68, 31, 24, 6, 61], ⟨457, true, (4607/31250)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [20, 59, 31, 2, 19, 62, 54], ⟨569, true, (613/5000)⟩⟩]
def state68 : List Endpoint := [⟨569, true, (613/5000)⟩, ⟨457, true, (4607/31250)⟩, ⟨367, true, (26779/200000)⟩, ⟨246, true, (101601/1000000)⟩, ⟨69, false, (308967/500000)⟩, ⟨469, true, (126843/1000000)⟩, ⟨346, true, (93599/1000000)⟩, ⟨56, false, (461943/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [44, 8, 64, 6, 12, 39, 24], ⟨16, true, (48513/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,4, true⟩, [10, 58, 32, 29, 78, 49, 48], ⟨47, false, (75079/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [12, 59, 63, 3, 79, 78, 14], ⟨37, true, (68401/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [13, 60, 64, 4, 42, 27], ⟨17, true, (7819/50000)⟩⟩, ⟨.polynomial 67, [79, 40, 12], ⟨45, true, (225233/500000)⟩⟩, ⟨.polynomial 0, [80, 4, 67], ⟨14, true, (71763/125000)⟩⟩, ⟨.polynomial 36, [4, 81, 66], ⟨67, false, (51829/125000)⟩⟩, ⟨.polynomial 37, [80, 3, 64], ⟨15, true, (17119/50000)⟩⟩]
def state69 : List Endpoint := [⟨15, true, (17119/50000)⟩, ⟨67, false, (51829/125000)⟩, ⟨14, true, (71763/125000)⟩, ⟨45, true, (225233/500000)⟩, ⟨17, true, (7819/50000)⟩, ⟨37, true, (68401/200000)⟩, ⟨47, false, (75079/125000)⟩, ⟨16, true, (48513/125000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 76, [14, 10, 68], ⟨347, true, (160247/500000)⟩⟩, ⟨.polynomial 41, [10, 70, 66], ⟨145, true, (20839/62500)⟩⟩, ⟨.polynomial 43, [69, 15, 60], ⟨489, true, (312843/1000000)⟩⟩, ⟨.polynomial 77, [88, 27, 5, 77, 22], ⟨48, true, (235107/1000000)⟩⟩, ⟨.polynomial 78, [89, 72, 87, 3, 10], ⟨346, true, (93617/1000000)⟩⟩, ⟨.polynomial 69, [8, 75, 88, 3, 60], ⟨456, true, (97219/1000000)⟩⟩, ⟨.polynomial 9, [90, 29, 6, 78, 23], ⟨56, true, (130211/500000)⟩⟩, ⟨.polynomial 50, [91, 15, 87, 79, 22], ⟨359, true, (197073/1000000)⟩⟩]
def state70 : List Endpoint := [⟨359, true, (197073/1000000)⟩, ⟨56, true, (130211/500000)⟩, ⟨456, true, (97219/1000000)⟩, ⟨346, true, (93617/1000000)⟩, ⟨48, true, (235107/1000000)⟩, ⟨489, true, (312843/1000000)⟩, ⟨145, true, (20839/62500)⟩, ⟨347, true, (160247/500000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def kept71 : List Endpoint := [⟨359, true, (197073/1000000)⟩, ⟨56, true, (130211/500000)⟩, ⟨456, true, (97219/1000000)⟩, ⟨346, true, (93617/1000000)⟩, ⟨48, true, (235107/1000000)⟩, ⟨489, true, (312843/1000000)⟩, ⟨145, true, (20839/62500)⟩, ⟨15, true, (17119/50000)⟩, ⟨67, false, (51829/125000)⟩, ⟨14, true, (71763/125000)⟩, ⟨45, true, (225233/500000)⟩, ⟨37, true, (68401/200000)⟩, ⟨47, false, (75079/125000)⟩, ⟨16, true, (48513/125000)⟩, ⟨569, true, (613/5000)⟩, ⟨367, true, (26779/200000)⟩, ⟨69, false, (308967/500000)⟩, ⟨56, false, (461943/1000000)⟩, ⟨145, false, (17019/31250)⟩, ⟨36, true, (8131/40000)⟩, ⟨189, true, (323681/1000000)⟩, ⟨156, true, (145681/500000)⟩, ⟨89, true, (481117/1000000)⟩, ⟨47, true, (203053/500000)⟩, ⟨357, true, (17337/100000)⟩, ⟨16, false, (281933/500000)⟩, ⟨345, false, (46909/100000)⟩, ⟨15, false, (325280997743/500000000000)⟩, ⟨49, false, (418888077819/500000000000)⟩, ⟨14, false, (374933/500000)⟩, ⟨45, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (53091/100000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (53091/100000)⟩, ⟨34, true, (14206378709/50000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked71 : references state70 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 18, 20, 23, 26, 29, 30, 31, 38, 41, 44, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96] = some kept71 := by decide +kernel

def steps71 : List Step := [⟨.polynomial 51, [9, 39, 7, 43, 18], ⟨17, true, (156503/1000000)⟩⟩, ⟨.polynomial 54, [48, 57, 22, 59, 47, 10, 31], ⟨136, true, (268913/1000000)⟩⟩, ⟨.polynomial 55, [48, 57, 16, 60, 2, 58, 32], ⟨369, true, (34117/200000)⟩⟩, ⟨.polynomial 13, [35, 12, 23, 59, 38, 7, 31], ⟨168, true, (177957/1000000)⟩⟩, ⟨.polynomial 15, [60, 28, 46, 61, 27, 50, 30], ⟨67, true, (11007/50000)⟩⟩, ⟨.polynomial 71, [62, 41, 51, 4, 24, 44, 22], ⟨137, true, (44829/250000)⟩⟩, ⟨.polynomial 58, [10, 40, 11, 5, 28, 49, 34], ⟨178, true, (34487/250000)⟩⟩, ⟨.polynomial 59, [17, 40, 52, 2, 60, 49, 35], ⟨567, true, (52707/500000)⟩⟩]
def state71 : List Endpoint := [⟨567, true, (52707/500000)⟩, ⟨178, true, (34487/250000)⟩, ⟨137, true, (44829/250000)⟩, ⟨67, true, (11007/50000)⟩, ⟨168, true, (177957/1000000)⟩, ⟨369, true, (34117/200000)⟩, ⟨136, true, (268913/1000000)⟩, ⟨17, true, (156503/1000000)⟩] ++ kept71
theorem checked71 : replayWithCorners facts clauses kept71 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 60, [65, 41, 62, 5, 19, 22, 24], ⟨357, true, (17343/100000)⟩⟩, ⟨.polynomial 82, [18, 42, 53, 60, 65, 43, 34], ⟨479, true, (62683/500000)⟩⟩, ⟨.polynomial 20, [66, 11, 12], ⟨45, true, (450641/1000000)⟩⟩, ⟨.polynomial 22, [67, 6, 53], ⟨47, true, (20307/50000)⟩⟩, ⟨.polynomial 61, [66, 11, 51], ⟨15, true, (342503/1000000)⟩⟩, ⟨.polynomial 24, [8, 64, 46], ⟨69, true, (20307/50000)⟩⟩, ⟨.polynomial 74, [17, 60, 16], ⟨345, true, (70959/250000)⟩⟩, ⟨.polynomial 62, [18, 13, 59], ⟨134, true, (45553/100000)⟩⟩]
def state72 : List Endpoint := [⟨134, true, (45553/100000)⟩, ⟨345, true, (70959/250000)⟩, ⟨69, true, (20307/50000)⟩, ⟨15, true, (342503/1000000)⟩, ⟨47, true, (20307/50000)⟩, ⟨45, true, (450641/1000000)⟩, ⟨479, true, (62683/500000)⟩, ⟨357, true, (17343/100000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 80, [19, 31, 58], ⟨347, true, (5008/15625)⟩⟩, ⟨.polynomial 28, [61, 58, 13], ⟨148, true, (363957/1000000)⟩⟩, ⟨.polynomial 63, [57, 10, 54], ⟨156, true, (145707/500000)⟩⟩, ⟨.polynomial 75, [12, 53, 50], ⟨189, true, (80987/250000)⟩⟩, ⟨.polynomial 65, [31, 28], ⟨36, true, (101693/500000)⟩⟩, ⟨.polynomial 32, [8], ⟨13, true, (342503/1000000)⟩⟩, ⟨.polynomial 33, [28], ⟨134, false, (41661/62500)⟩⟩, ⟨.polynomial 33, [7], ⟨145, false, (54447/100000)⟩⟩]
def state73 : List Endpoint := [⟨145, false, (54447/100000)⟩, ⟨134, false, (41661/62500)⟩, ⟨13, true, (342503/1000000)⟩, ⟨36, true, (101693/500000)⟩, ⟨189, true, (80987/250000)⟩, ⟨156, true, (145707/500000)⟩, ⟨148, true, (363957/1000000)⟩, ⟨347, true, (5008/15625)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 34, [9], ⟨135, false, (179041/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 4,5, false⟩, [54, 69, 38, 81, 14, 31], ⟨456, true, (97241/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 3,4, false⟩, [38, 68, 21, 82, 84, 9], ⟨346, true, (4681/50000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 4,9, false⟩, [39, 69, 22, 83, 82, 17], ⟨469, true, (31717/250000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 0,9, false⟩, [56, 0, 14, 84, 56], ⟨69, false, (617909/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,6, false⟩, [56, 68, 28, 83, 8, 75, 27], ⟨367, true, (133927/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [1, 63, 81, 25, 19, 4, 75], ⟨457, true, (29493/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [57, 5, 77, 4, 9, 40, 18], ⟨16, true, (388419/1000000)⟩⟩]
def state74 : List Endpoint := [⟨16, true, (388419/1000000)⟩, ⟨457, true, (29493/200000)⟩, ⟨367, true, (133927/1000000)⟩, ⟨69, false, (617909/1000000)⟩, ⟨469, true, (31717/250000)⟩, ⟨346, true, (4681/50000)⟩, ⟨456, true, (97241/1000000)⟩, ⟨135, false, (179041/250000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def kept75 : List Endpoint := [⟨16, true, (388419/1000000)⟩, ⟨457, true, (29493/200000)⟩, ⟨367, true, (133927/1000000)⟩, ⟨346, true, (4681/50000)⟩, ⟨456, true, (97241/1000000)⟩, ⟨135, false, (179041/250000)⟩, ⟨145, false, (54447/100000)⟩, ⟨134, false, (41661/62500)⟩, ⟨189, true, (80987/250000)⟩, ⟨156, true, (145707/500000)⟩, ⟨148, true, (363957/1000000)⟩, ⟨15, true, (342503/1000000)⟩, ⟨47, true, (20307/50000)⟩, ⟨357, true, (17343/100000)⟩, ⟨137, true, (44829/250000)⟩, ⟨56, true, (130211/500000)⟩, ⟨14, true, (71763/125000)⟩, ⟨16, false, (281933/500000)⟩, ⟨345, false, (46909/100000)⟩, ⟨49, false, (418888077819/500000000000)⟩, ⟨14, false, (374933/500000)⟩, ⟨45, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (53091/100000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (53091/100000)⟩, ⟨34, true, (14206378709/50000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked75 : references state74 [0, 1, 2, 5, 6, 7, 8, 9, 12, 13, 14, 19, 20, 23, 26, 33, 41, 57, 58, 60, 61, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92] = some kept75 := by decide +kernel

def steps75 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,4, true⟩, [5, 29, 14, 13, 48, 21, 20], ⟨47, false, (150151/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [7, 30, 34, 2, 17, 12], ⟨17, true, (39141/250000)⟩⟩, ⟨.polynomial 67, [48, 17, 6], ⟨45, true, (450663/1000000)⟩⟩, ⟨.polynomial 0, [49, 3, 37], ⟨14, true, (574419/1000000)⟩⟩, ⟨.polynomial 37, [48, 2, 33], ⟨15, true, (85641/250000)⟩⟩, ⟨.polynomial 76, [8, 7, 37], ⟨347, true, (320547/1000000)⟩⟩, ⟨.polynomial 41, [7, 39, 35], ⟨145, true, (66693/200000)⟩⟩, ⟨.polynomial 77, [55, 17, 3, 45, 14], ⟨48, true, (117639/500000)⟩⟩]
def state75 : List Endpoint := [⟨48, true, (117639/500000)⟩, ⟨145, true, (66693/200000)⟩, ⟨347, true, (320547/1000000)⟩, ⟨15, true, (85641/250000)⟩, ⟨14, true, (574419/1000000)⟩, ⟨45, true, (450663/1000000)⟩, ⟨17, true, (39141/250000)⟩, ⟨47, false, (150151/250000)⟩] ++ kept75
theorem checked75 : replayWithCorners facts clauses kept75 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 78, [56, 40, 54, 2, 7], ⟨346, true, (9363/100000)⟩⟩, ⟨.polynomial 69, [6, 43, 55, 2, 29], ⟨456, true, (97249/1000000)⟩⟩, ⟨.polynomial 9, [57, 19, 5, 46, 15], ⟨56, true, (260517/1000000)⟩⟩, ⟨.polynomial 51, [7, 40, 6, 44, 17], ⟨17, true, (39157/250000)⟩⟩, ⟨.polynomial 54, [49, 58, 21, 60, 48, 8, 33], ⟨136, true, (268977/1000000)⟩⟩, ⟨.polynomial 13, [35, 9, 21, 59, 38, 5, 32], ⟨168, true, (178079/1000000)⟩⟩, ⟨.polynomial 15, [60, 27, 46, 61, 26, 50, 32], ⟨67, true, (220159/1000000)⟩⟩, ⟨.polynomial 59, [12, 38, 50, 0, 58, 47, 34], ⟨567, true, (52719/500000)⟩⟩]
def state76 : List Endpoint := [⟨567, true, (52719/500000)⟩, ⟨67, true, (220159/1000000)⟩, ⟨168, true, (178079/1000000)⟩, ⟨136, true, (268977/1000000)⟩, ⟨17, true, (39157/250000)⟩, ⟨56, true, (260517/1000000)⟩, ⟨456, true, (97249/1000000)⟩, ⟨346, true, (9363/100000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 82, [12, 39, 50, 57, 62, 40, 33], ⟨479, true, (62709/500000)⟩⟩, ⟨.polynomial 20, [63, 6, 7], ⟨45, true, (225383/500000)⟩⟩, ⟨.polynomial 61, [62, 6, 47], ⟨15, true, (85657/250000)⟩⟩, ⟨.polynomial 24, [4, 60, 42], ⟨69, true, (406159/1000000)⟩⟩, ⟨.polynomial 74, [11, 56, 10], ⟨345, true, (283879/1000000)⟩⟩, ⟨.polynomial 62, [12, 8, 55], ⟨134, true, (455607/1000000)⟩⟩, ⟨.polynomial 80, [13, 24, 54], ⟨347, true, (320557/1000000)⟩⟩, ⟨.polynomial 28, [57, 54, 9], ⟨148, true, (364079/1000000)⟩⟩]
def state77 : List Endpoint := [⟨148, true, (364079/1000000)⟩, ⟨347, true, (320557/1000000)⟩, ⟨134, true, (455607/1000000)⟩, ⟨345, true, (283879/1000000)⟩, ⟨69, true, (406159/1000000)⟩, ⟨15, true, (85657/250000)⟩, ⟨45, true, (225383/500000)⟩, ⟨479, true, (62709/500000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def kept78 : List Endpoint := [⟨148, true, (364079/1000000)⟩, ⟨347, true, (320557/1000000)⟩, ⟨134, true, (455607/1000000)⟩, ⟨345, true, (283879/1000000)⟩, ⟨69, true, (406159/1000000)⟩, ⟨15, true, (85657/250000)⟩, ⟨45, true, (225383/500000)⟩, ⟨479, true, (62709/500000)⟩, ⟨567, true, (52719/500000)⟩, ⟨67, true, (220159/1000000)⟩, ⟨145, true, (66693/200000)⟩, ⟨14, true, (574419/1000000)⟩, ⟨47, false, (150151/250000)⟩, ⟨16, true, (388419/1000000)⟩, ⟨345, false, (46909/100000)⟩, ⟨49, false, (418888077819/500000000000)⟩, ⟨14, false, (374933/500000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (14206378709/50000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked78 : references state77 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 17, 20, 23, 24, 42, 43, 44, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 72, 73, 74] = some kept78 := by decide +kernel

def steps78 : List Step := [⟨.polynomial 29, [27, 7, 18], ⟨149, true, (155709/500000)⟩⟩, ⟨.polynomial 63, [24, 9, 21], ⟨156, true, (145719/500000)⟩⟩, ⟨.polynomial 32, [7], ⟨13, true, (85657/250000)⟩⟩, ⟨.polynomial 33, [13], ⟨134, false, (133307/200000)⟩⟩, ⟨.polynomial 33, [6], ⟨145, false, (544393/1000000)⟩⟩, ⟨.polynomial 34, [8], ⟨135, false, (716121/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 4,5, false⟩, [22, 34, 19, 45, 12, 16], ⟨456, true, (48631/500000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 3,4, false⟩, [19, 33, 16, 46, 47, 8], ⟨346, true, (93631/1000000)⟩⟩]
def state78 : List Endpoint := [⟨346, true, (93631/1000000)⟩, ⟨456, true, (48631/500000)⟩, ⟨135, false, (716121/1000000)⟩, ⟨145, false, (544393/1000000)⟩, ⟨134, false, (133307/200000)⟩, ⟨13, true, (85657/250000)⟩, ⟨156, true, (145719/500000)⟩, ⟨149, true, (155709/500000)⟩] ++ kept78
theorem checked78 : replayWithCorners facts clauses kept78 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.barycentric ⟨(0,4,7), 6, 4,9, false⟩, [20, 34, 17, 47, 46, 15], ⟨469, true, (63441/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 0,9, false⟩, [24, 0, 13, 48, 24], ⟨69, false, (123579/200000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [0, 27, 44, 19, 16, 3, 39], ⟨457, true, (147489/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [25, 4, 41, 3, 8, 22, 16], ⟨16, true, (194291/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [7, 35, 39, 1, 23, 17], ⟨17, true, (156661/1000000)⟩⟩]
def state79 : List Endpoint := [⟨17, true, (156661/1000000)⟩, ⟨16, true, (194291/500000)⟩, ⟨457, true, (147489/1000000)⟩, ⟨69, false, (123579/200000)⟩, ⟨469, true, (63441/500000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-85657/250000),[])]
def factor2 : Polynomial := [(1,[5]), (-1,[0]), ((-574419/1000000),[])]
def factor3 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-279/1000),[])]
def factor4 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor5 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((133307/200000),[])]
def factor6 : Polynomial := [(-1,[4, 5]), (1,[2, 5]), (-1,[2]), ((716121/1000000),[])]
def factor7 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-364079/1000000),[])]
def factor8 : Polynomial := [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), ((133307/200000),[])]
def factor9 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-155709/500000),[])]
def factor10 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[6, 13]), (-1,[5, 6]), (-1,[7, 12]), (1,[5, 12]), ((-279/1000),[])]
def factor12 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-194291/500000),[])]
def factor13 : Polynomial := [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6]), ((-145719/500000),[])]
def factor14 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-279/1000),[])]
def factor15 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-156661/1000000),[])]
def factor17 : Polynomial := [(-1,[4, 9]), (-1,[5, 8]), (1,[4, 5]), (1,[8]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[7]), (-1,[0]), (-1,[3, 6]), (1,[0, 6]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-93/1000),[])]
def factor22 : Polynomial := [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2]), ((-93/1000),[])]
def factor23 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
namespace CoordinateRelation28
def rel : Relation := Relation.quad (0,5,9,1) [7] false
end CoordinateRelation28
def factor28 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[5, 12]), ((-449/1000),[])]
namespace CoordinateRelation29
def rel : Relation := Relation.quad (4,5,1,6) [7] false
end CoordinateRelation29
def factor29 : Polynomial := [(1,[4, 5]), (-1,[3, 4]), ((551/1000),[]), (-1,[7]), (-1,[5, 6]), (1,[3, 6])]
namespace CoordinateRelation30
def rel : Relation := Relation.quad (4,5,1,8) [6, 7] false
end CoordinateRelation30
def factor30 : Polynomial := [(1,[4, 5]), (-1,[3, 4]), ((32/125),[]), (-1,[11]), (-1,[5, 10]), (1,[3, 10])]
namespace CoordinateRelation31
def rel : Relation := Relation.quad (4,5,7,8) [6] false
end CoordinateRelation31
def factor31 : Polynomial := [(1,[4, 9]), (-1,[3, 4]), (-1,[8]), ((551/1000),[]), (1,[8, 11]), (-1,[11]), (-1,[9, 10]), (1,[3, 10])]
namespace CoordinateRelation32
def rel : Relation := Relation.quad (4,9,1,6) [7] false
end CoordinateRelation32
def factor32 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[3, 6]), (1,[13]), (1,[5, 12]), (-1,[3, 12]), ((-449/1000),[])]
namespace CoordinateRelation33
def rel : Relation := Relation.quad (4,9,1,8) [6, 7] false
end CoordinateRelation33
def factor33 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[3, 10]), (1,[13]), (1,[5, 12]), (-1,[3, 12]), ((-93/125),[])]
namespace CoordinateRelation34
def rel : Relation := Relation.quad (4,9,7,8) [6] false
end CoordinateRelation34
def factor34 : Polynomial := [(1,[8, 11]), (-1,[11]), (-1,[9, 10]), (1,[3, 10]), (-1,[8, 13]), (1,[13]), (1,[9, 12]), (-1,[3, 12]), ((-449/1000),[])]
namespace CoordinateRelation35
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation35
def factor35 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
def factor36 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor37 : Polynomial := [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12]), ((-347/500),[])]
def factor38 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor39 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor40 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-93/1000),[])]
def factor41 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor42 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor43 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42, factor43]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state79, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (85657/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((85657/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (574419/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((574419/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (133307/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((133307/200000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨135, false, (716121/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,1)) ≤ (((716121/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨148, true, (364079/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((364079/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨145, true, (66693/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change (((66693/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,1)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (155709/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((155709/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨169, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,9) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (194291/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((194291/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨156, true, (145719/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,6) true hs (by decide) (by decide +kernel)
    change (((145719/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,6)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (156661/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((156661/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨157, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,5,9,1) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation28.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation28.rel.index facts true).getD [] = (CoordinateRelation28.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation28.rel.terms) hs (by decide +kernel) hr
    unfold factor28
    norm_num [CoordinateRelation28.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (4,5,1,6) [7] false (by decide +kernel)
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
  · have hr := quad_cost_clause p.domain hs (4,5,1,8) [6, 7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation30.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation30.rel.index facts true).getD [] = (CoordinateRelation30.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation30.rel.terms) hs (by decide +kernel) hr
    unfold factor30
    norm_num [CoordinateRelation30.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (4,5,7,8) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation31.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation31.rel.index facts true).getD [] = (CoordinateRelation31.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation31.rel.terms) hs (by decide +kernel) hr
    unfold factor31
    norm_num [CoordinateRelation31.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (4,9,1,6) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation32.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation32.rel.index facts true).getD [] = (CoordinateRelation32.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation32.rel.terms) hs (by decide +kernel) hr
    unfold factor32
    norm_num [CoordinateRelation32.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (4,9,1,8) [6, 7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation33.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation33.rel.index facts true).getD [] = (CoordinateRelation33.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation33.rel.terms) hs (by decide +kernel) hr
    unfold factor33
    norm_num [CoordinateRelation33.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (4,9,7,8) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation34.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation34.rel.index facts true).getD [] = (CoordinateRelation34.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation34.rel.terms) hs (by decide +kernel) hr
    unfold factor34
    norm_num [CoordinateRelation34.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation35.terms (by simpa [CoordinateRelation35.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation35.terms) hs (by decide +kernel) hr
    unfold factor35
    norm_num [CoordinateRelation35.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨49, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,9)) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor41
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor42
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor43
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]

def terminalBox : Box := [((134903/1000000),(5711/20000)), ((64373/500000),(207421/500000)), ((541661/1000000),(407153/500000)), ((42697/100000),(25429/40000)), ((541661/1000000),(788723/1000000)), ((354607/500000),(857251/1000000)), ((12641/20000),(408813/500000)), ((51317/125000),(539011/1000000)), ((227239/1000000),(93941/200000)), ((333561/500000),(826629/1000000)), ((389839/500000),1), ((134903/1000000),(116581/500000)), ((137231/1000000),(468901/1000000)), ((901741/1000000),1)]

def box0 : Box := [((31267/250000),(723/2500)), ((124019/1000000),(109199/200000)), ((53091/100000),(867571/1000000)), ((212333/500000),(330753/500000)), ((53091/100000),(198923/250000)), ((699487/1000000),(437467/500000)), ((79313/200000),(220/251)), ((336863/1000000),(47691/62500)), ((83003/500000),(622099/1000000)), ((546327/1000000),(218733/250000)), ((89279/125000),1), ((31267/250000),(179209/500000)), ((124019/1000000),(54869/100000)), ((856223/1000000),1)]
def cutGroup0 : List Cut := [⟨0,1,false,(109199/200000)⟩, ⟨1,5,true,(103999/200000)⟩, ⟨2,5,true,(699487/1000000)⟩, ⟨3,12,false,(54869/100000)⟩, ⟨4,10,true,(89279/125000)⟩, ⟨5,3,false,(330753/500000)⟩, ⟨6,4,false,(198923/250000)⟩, ⟨7,11,false,(179209/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmmppp.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31267/250000),(723/2500)), ((124019/1000000),(109199/200000)), ((53091/100000),(867571/1000000)), ((212333/500000),(329037/500000)), ((53091/100000),(198923/250000)), ((699487/1000000),(43077/50000)), ((263813/500000),(220/251)), ((336863/1000000),(83031/125000)), ((83003/500000),(622099/1000000)), ((546327/1000000),(218733/250000)), ((89279/125000),1), ((31267/250000),(179209/500000)), ((124019/1000000),(243111/500000)), ((172641/200000),1)]
def cutGroup1 : List Cut := [⟨8,3,false,(329037/500000)⟩, ⟨9,13,true,(860113/1000000)⟩, ⟨10,5,false,(43077/50000)⟩, ⟨10,12,false,(243111/500000)⟩, ⟨10,13,true,(172641/200000)⟩, ⟨11,7,false,(667399/1000000)⟩, ⟨12,6,true,(263813/500000)⟩, ⟨13,7,false,(83031/125000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31267/250000),(723/2500)), ((124019/1000000),(109199/200000)), ((53091/100000),(867571/1000000)), ((212333/500000),(329037/500000)), ((53091/100000),(198923/250000)), ((699487/1000000),(43077/50000)), ((263813/500000),(220/251)), ((376143/1000000),(83031/125000)), ((217019/1000000),(280981/500000)), ((629567/1000000),(859873/1000000)), ((89279/125000),1), ((31267/250000),(179209/500000)), ((124019/1000000),(243111/500000)), ((172641/200000),1)]
def cutGroup2 : List Cut := [⟨14,8,false,(592821/1000000)⟩, ⟨15,9,false,(43077/50000)⟩, ⟨16,8,true,(106359/500000)⟩, ⟨17,9,false,(859873/1000000)⟩, ⟨18,9,true,(629567/1000000)⟩, ⟨19,8,false,(280981/500000)⟩, ⟨20,7,true,(376143/1000000)⟩, ⟨21,8,true,(217019/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31267/250000),(723/2500)), ((126277/1000000),(86943/200000)), ((53091/100000),(412759/500000)), ((106441/250000),(329037/500000)), ((266583/500000),(198923/250000)), ((699487/1000000),(43077/50000)), ((62391/100000),(220/251)), ((376143/1000000),(160399/250000)), ((217019/1000000),(280981/500000)), ((629567/1000000),(859873/1000000)), ((89279/125000),1), ((31267/250000),(179209/500000)), ((126277/1000000),(243111/500000)), ((172641/200000),1)]
def cutGroup3 : List Cut := [⟨22,6,true,(62391/100000)⟩, ⟨23,7,false,(160399/250000)⟩, ⟨24,2,false,(412759/500000)⟩, ⟨25,12,true,(126277/1000000)⟩, ⟨26,1,true,(126277/1000000)⟩, ⟨27,1,false,(86943/200000)⟩, ⟨27,3,true,(106441/250000)⟩, ⟨28,4,true,(266583/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31267/250000),(723/2500)), ((126277/1000000),(86943/200000)), ((266583/500000),(412759/500000)), ((106441/250000),(329037/500000)), ((266583/500000),(198923/250000)), ((699487/1000000),(43077/50000)), ((62391/100000),(220/251)), ((376143/1000000),(272649/500000)), ((217019/1000000),(103057/200000)), ((629567/1000000),(859873/1000000)), ((89279/125000),1), ((31267/250000),(123279/500000)), ((126277/1000000),(243111/500000)), ((87851/100000),1)]
def cutGroup4 : List Cut := [⟨29,7,false,(625859/1000000)⟩, ⟨30,11,false,(291499/1000000)⟩, ⟨31,8,false,(105447/200000)⟩, ⟨32,7,false,(272649/500000)⟩, ⟨33,11,false,(123279/500000)⟩, ⟨33,13,true,(87851/100000)⟩, ⟨34,8,false,(103057/200000)⟩, ⟨35,2,true,(266583/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((133001/1000000),(287121/1000000)), ((31913/250000),(86943/200000)), ((266583/500000),(412759/500000)), ((106441/250000),(329037/500000)), ((266583/500000),(198923/250000)), ((35371/50000),(43077/50000)), ((62391/100000),(220/251)), ((376143/1000000),(272649/500000)), ((217019/1000000),(103057/200000)), ((629567/1000000),(859873/1000000)), ((89279/125000),1), ((133263/1000000),(123279/500000)), ((31913/250000),(473893/1000000)), ((87851/100000),1)]
def cutGroup5 : List Cut := [⟨0,0,true,(133001/1000000)⟩, ⟨36,1,true,(31913/250000)⟩, ⟨37,0,false,(288691/1000000)⟩, ⟨2,0,false,(287121/1000000)⟩, ⟨2,5,true,(35371/50000)⟩, ⟨3,12,false,(473893/1000000)⟩, ⟨38,12,true,(31913/250000)⟩, ⟨39,11,true,(133263/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((133001/1000000),(287121/1000000)), ((31913/250000),(86943/200000)), ((266583/500000),(411397/500000)), ((106441/250000),(81973/125000)), ((266583/500000),(791789/1000000)), ((35371/50000),(859969/1000000)), ((62391/100000),(822017/1000000)), ((376143/1000000),(272649/500000)), ((217019/1000000),(103057/200000)), ((629567/1000000),(859873/1000000)), ((769023/1000000),1), ((133263/1000000),(123279/500000)), ((31913/250000),(473893/1000000)), ((885363/1000000),1)]
def cutGroup6 : List Cut := [⟨4,2,false,(411397/500000)⟩, ⟨4,10,true,(769023/1000000)⟩, ⟨5,3,false,(65773/100000)⟩, ⟨6,4,false,(791789/1000000)⟩, ⟨8,3,false,(81973/125000)⟩, ⟨9,13,true,(885363/1000000)⟩, ⟨10,5,false,(859969/1000000)⟩, ⟨40,6,false,(822017/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((26757/200000),(287121/1000000)), ((31913/250000),(86943/200000)), ((266583/500000),(411397/500000)), ((106441/250000),(644769/1000000)), ((266583/500000),(791789/1000000)), ((35371/50000),(859969/1000000)), ((313083/500000),(822017/1000000)), ((204329/500000),(272649/500000)), ((55163/250000),(103057/200000)), ((327643/500000),(208411/250000)), ((769023/1000000),1), ((26757/200000),(123279/500000)), ((31913/250000),(473893/1000000)), ((885363/1000000),1)]
def cutGroup7 : List Cut := [⟨17,9,false,(208411/250000)⟩, ⟨18,9,true,(327643/500000)⟩, ⟨20,3,false,(644769/1000000)⟩, ⟨20,7,true,(204329/500000)⟩, ⟨21,8,true,(55163/250000)⟩, ⟨22,6,true,(313083/500000)⟩, ⟨41,0,true,(26757/200000)⟩, ⟨42,11,true,(26757/200000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((26757/200000),(287121/1000000)), ((64033/500000),(8461/20000)), ((266583/500000),(817999/1000000)), ((426637/1000000),(644769/1000000)), ((10781/20000),(791789/1000000)), ((35371/50000),(859969/1000000)), ((313083/500000),(822017/1000000)), ((204329/500000),(27073/50000)), ((55163/250000),(9847/20000)), ((327643/500000),(208411/250000)), ((769023/1000000),1), ((26757/200000),(123279/500000)), ((64033/500000),(473893/1000000)), ((885363/1000000),1)]
def cutGroup8 : List Cut := [⟨24,2,false,(817999/1000000)⟩, ⟨25,12,true,(64033/500000)⟩, ⟨26,1,true,(64033/500000)⟩, ⟨27,1,false,(8461/20000)⟩, ⟨27,3,true,(426637/1000000)⟩, ⟨28,4,true,(10781/20000)⟩, ⟨31,8,false,(9847/20000)⟩, ⟨32,7,false,(27073/50000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((26959/200000),(5711/20000)), ((25649/200000),(8461/20000)), ((10781/20000),(817999/1000000)), ((426637/1000000),(644769/1000000)), ((10781/20000),(791789/1000000)), ((354607/500000),(859969/1000000)), ((313083/500000),(822017/1000000)), ((204329/500000),(27073/50000)), ((55163/250000),(47807/100000)), ((327643/500000),(208411/250000)), ((769023/1000000),1), ((26757/200000),(23751/100000)), ((64033/500000),(473893/1000000)), ((35851/40000),1)]
def cutGroup9 : List Cut := [⟨33,11,false,(23751/100000)⟩, ⟨33,13,true,(35851/40000)⟩, ⟨34,8,false,(47807/100000)⟩, ⟨35,2,true,(10781/20000)⟩, ⟨0,0,true,(26959/200000)⟩, ⟨36,1,true,(25649/200000)⟩, ⟨2,0,false,(5711/20000)⟩, ⟨2,5,true,(354607/500000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((26959/200000),(5711/20000)), ((25649/200000),(8461/20000)), ((10781/20000),(408813/500000)), ((426637/1000000),(644769/1000000)), ((10781/20000),(788723/1000000)), ((354607/500000),(859193/1000000)), ((313083/500000),(822017/1000000)), ((204329/500000),(27073/50000)), ((55163/250000),(47807/100000)), ((327643/500000),(208411/250000)), ((389839/500000),1), ((13483/100000),(23751/100000)), ((25649/200000),(468901/1000000)), ((35851/40000),1)]
def cutGroup10 : List Cut := [⟨3,12,false,(469323/1000000)⟩, ⟨38,12,true,(25649/200000)⟩, ⟨39,11,true,(13483/100000)⟩, ⟨4,2,false,(408813/500000)⟩, ⟨4,10,true,(389839/500000)⟩, ⟨6,4,false,(788723/1000000)⟩, ⟨10,5,false,(859193/1000000)⟩, ⟨10,12,false,(468901/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((26959/200000),(5711/20000)), ((25649/200000),(8461/20000)), ((10781/20000),(408813/500000)), ((426637/1000000),(25429/40000)), ((10781/20000),(788723/1000000)), ((354607/500000),(859193/1000000)), ((12641/20000),(408813/500000)), ((51317/125000),(27073/50000)), ((227239/1000000),(47807/100000)), ((333561/500000),(826629/1000000)), ((389839/500000),1), ((13483/100000),(23751/100000)), ((137231/1000000),(468901/1000000)), ((35851/40000),1)]
def cutGroup11 : List Cut := [⟨40,6,false,(408813/500000)⟩, ⟨11,12,true,(137231/1000000)⟩, ⟨17,9,false,(826629/1000000)⟩, ⟨18,9,true,(333561/500000)⟩, ⟨20,3,false,(25429/40000)⟩, ⟨20,7,true,(51317/125000)⟩, ⟨21,8,true,(227239/1000000)⟩, ⟨22,6,true,(12641/20000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def box12 : Box := [((134903/1000000),(5711/20000)), ((64373/500000),(207421/500000)), ((10781/20000),(407153/500000)), ((42697/100000),(25429/40000)), ((541661/1000000),(788723/1000000)), ((354607/500000),(857251/1000000)), ((12641/20000),(408813/500000)), ((51317/125000),(27073/50000)), ((227239/1000000),(47807/100000)), ((333561/500000),(826629/1000000)), ((389839/500000),1), ((134903/1000000),(23751/100000)), ((137231/1000000),(468901/1000000)), ((35851/40000),1)]
def cutGroup12 : List Cut := [⟨41,0,true,(134903/1000000)⟩, ⟨42,11,true,(134903/1000000)⟩, ⟨24,2,false,(407153/500000)⟩, ⟨43,5,false,(857251/1000000)⟩, ⟨26,1,true,(64373/500000)⟩, ⟨27,1,false,(207421/500000)⟩, ⟨27,3,true,(42697/100000)⟩, ⟨28,4,true,(541661/1000000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some box12 := by
  decide +kernel

def cutGroup13 : List Cut := [⟨32,7,false,(539011/1000000)⟩, ⟨33,11,false,(116581/500000)⟩, ⟨33,13,true,(901741/1000000)⟩, ⟨34,8,false,(93941/200000)⟩, ⟨35,2,true,(541661/1000000)⟩]
theorem cutCheck13 : refineBox coordinateFactors box12 cutGroup13 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRmmppp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state79, e.Holds (areaVars W)) :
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
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 6)
    (hbox : BoundsRmmppp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hAEP hAQS hBFP hBQS hCFP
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
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
  have hkept11 := retain_endpoints hstate10 retainChecked11
  have hstate11 := replayWithCorners_sound hs hx hr hkept11 checked11
  have hstate12 := replayWithCorners_sound hs hx hr hstate11 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hkept15 := retain_endpoints hstate14 retainChecked15
  have hstate15 := replayWithCorners_sound hs hx hr hkept15 checked15
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hkept20 := retain_endpoints hstate19 retainChecked20
  have hstate20 := replayWithCorners_sound hs hx hr hkept20 checked20
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hkept25 := retain_endpoints hstate24 retainChecked25
  have hstate25 := replayWithCorners_sound hs hx hr hkept25 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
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
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hkept37 := retain_endpoints hstate36 retainChecked37
  have hstate37 := replayWithCorners_sound hs hx hr hkept37 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hkept40 := retain_endpoints hstate39 retainChecked40
  have hstate40 := replayWithCorners_sound hs hx hr hkept40 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hkept45 := retain_endpoints hstate44 retainChecked45
  have hstate45 := replayWithCorners_sound hs hx hr hkept45 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hkept49 := retain_endpoints hstate48 retainChecked49
  have hstate49 := replayWithCorners_sound hs hx hr hkept49 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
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
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hkept71 := retain_endpoints hstate70 retainChecked71
  have hstate71 := replayWithCorners_sound hs hx hr hkept71 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hkept75 := retain_endpoints hstate74 retainChecked75
  have hstate75 := replayWithCorners_sound hs hx hr hkept75 checked75
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hkept78 := retain_endpoints hstate77 retainChecked78
  have hstate78 := replayWithCorners_sound hs hx hr hkept78 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  exact coordinate_bounds p hbox hs hstate79


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (8,9,6) false, Bracket.fact (8,9,7) true, Bracket.fact (5,7,8) true, Bracket.fact (4,1,6) true, Bracket.fact (3,6,9) true, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,4,7) true, Bracket.fact (2,4,6) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,6,8) false, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (2,5,6) false, Bracket.fact (2,7,9) true, Bracket.fact (3,5,6) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 6)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) true :: Bracket.fact (0,7,9) true :: Bracket.fact (2,5,6) false :: Bracket.fact (2,7,9) true :: Bracket.fact (3,5,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) true hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) false hCFP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-234565087563/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-135785383771/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 7 false
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((-1736744413/8000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,4,7) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,6,8) false) := by
    apply Bracket.fact_intro (0,6,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 8 true
            [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10])] ((-32640167477/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,6,8) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-270615405189/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (0,6,9) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-77351972637/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (0,7,8) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,4,6) true) := by
    apply Bracket.fact_intro (2,4,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 6 false
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((1254017279/15625000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,4,6) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-355493994601/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,4,7) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,5,7) true) := by
    apply Bracket.fact_intro (2,5,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 7 false
            [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1])] ((6549431937/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,5,7) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-10136079057/31250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,1,6) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-115927365371/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (2,1,7) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-1745762159/31250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb12 := (Bracket.fact (2,6,8) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (2,6,9) true) := by
    apply Bracket.fact_intro (2,6,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((-166726963479/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (2,6,9) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-115299077593/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb14 := (Bracket.fact (2,7,8) false) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-17989/250000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (3,5,7) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (3,6,9) true) := by
    apply Bracket.fact_intro (3,6,9) true
    have hl := p.domain.abs_clearance (a := 3) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 6 9 false
            [(-1,[6, 13]), (1,[2, 13]), (1,[7, 12]), (-1,[2, 7])] ((1011370323/25000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb16 := (Bracket.fact (3,6,9) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((7570879093/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb17 := (Bracket.fact (4,1,6) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-19288768087/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb18 := (Bracket.fact (5,7,8) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (8,9,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 6) (V 3) (V 4) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 4 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 3 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hnear hfar
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 9 8 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,7)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (4,9,7)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (8,9,7) true
    change 0 < sarea (W 8) (W 9) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb19 := (Bracket.fact (8,9,7) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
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
  exact ht20

def seeds : List Endpoint := [⟨179, false, (78160309511/500000000000)⟩, ⟨169, false, (188902303457/500000000000)⟩, ⟨149, false, (105782623461/250000000000)⟩, ⟨145, false, (128349583603/250000000000)⟩, ⟨349, false, (2861781047/4000000000)⟩, ⟨345, false, (458339/1000000)⟩, ⟨249, false, (17352623191/20000000000)⟩, ⟨246, false, (127359890457/500000000000)⟩, ⟨124, false, (207182603401/250000000000)⟩, ⟨19, false, (84677424887/250000000000)⟩, ⟨15, false, (142433120401/250000000000)⟩, ⟨49, false, (825016353523/1000000000000)⟩, ⟨14, false, (180587/250000)⟩, ⟨45, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (105674462669/1000000000000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (541661/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (59922627167/125000000000)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (15264153447/125000000000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (74015916819/125000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨67, true, (24424136719/200000000000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (6017061481/62500000000)⟩, ⟨16, true, (334721039/1250000000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (17530356939/40000000000)⟩, ⟨36, true, (234565087563/1000000000000)⟩, ⟨35, true, (541661/1000000)⟩, ⟨34, true, (293104303287/1000000000000)⟩, ⟨29, true, (117240198741/1000000000000)⟩, ⟨27, true, (99176290191/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (36889894449/200000000000)⟩, ⟨24, true, (86252728991/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,7,9) true (78160309511/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 7 9 true
              [(1,[8, 13]), (-1,[5, 8]), (-1,[9, 12]), (1,[5, 12])] ((78160309511/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (1,6,9) true (188902303457/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 6 9 true
              [(1,[6, 13]), (-1,[5, 6]), (-1,[7, 12]), (1,[5, 12])] ((188902303457/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (105782623461/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((105782623461/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (128349583603/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((128349583603/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (2861781047/4000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((2861781047/4000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (458339/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((458339/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (17352623191/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((17352623191/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,6) true (127359890457/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 6 true
              [(1,[7]), (-1,[1, 7]), (-1,[3, 6]), (1,[1, 3])] ((127359890457/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (207182603401/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((207182603401/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,9) false (84677424887/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 9 false
              [(1,[5, 12]), (-1,[0, 12])] ((84677424887/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (142433120401/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((142433120401/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (825016353523/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((825016353523/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (180587/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((180587/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,7) true (105674462669/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 7 false
              [(-1,[4, 9]), (1,[3, 4]), (1,[9]), (1,[8]), (-1,[]), (-1,[3, 8])] ((-105674462669/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (541661/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-541661/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (59922627167/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-59922627167/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,9) false (15264153447/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 true
              [(-1,[1, 13]), (-1,[5, 12]), (1,[1, 5])] ((-15264153447/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (74015916819/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-74015916819/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,6,7) true (24424136719/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 7 false
              [(-1,[6, 9]), (1,[0, 6]), (1,[7, 8]), (-1,[0, 8])] ((-24424136719/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,1,7) false (6017061481/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 7 true
              [(-1,[5, 8]), (1,[0, 8])] ((-6017061481/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,1,6) false (334721039/1250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 6 true
              [(-1,[5, 6]), (1,[0, 6])] ((-334721039/1250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (17530356939/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-17530356939/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,6) true (234565087563/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
              [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-234565087563/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (541661/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-541661/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (293104303287/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-293104303287/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,9) true (117240198741/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 false
              [(-1,[1, 13]), (1,[0, 1]), (-1,[0, 12])] ((-117240198741/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,7) true (99176290191/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 7 false
              [(-1,[1, 9]), (1,[0, 1]), (-1,[0, 8])] ((-99176290191/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (36889894449/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-36889894449/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,4) true (86252728991/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-86252728991/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,4,1) 6
def clause : Clause := [[(1,[14]), (-1,[46]), (-1,[146]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,4,7) 6
def clause : Clause := [[(1,[47]), (-1,[46]), (-1,[467]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,0,3,1,6⟩
def clause : Clause := [[(-1,[34, 146]), (1,[14, 346]), (-1,[46, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,0,3,8,9⟩
def clause : Clause := [[(-1,[34, 489]), (1,[48, 349]), (-1,[49, 348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,0,5,1,6⟩
def clause : Clause := [[(-1,[45, 146]), (1,[14, 456]), (-1,[46, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,0,1,6,9⟩
def clause : Clause := [[(1,[14, 469]), (-1,[46, 149]), (-1,[49, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(-1,[35, 157]), (1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,0,4,5,7⟩
def clause : Clause := [[(-1,[14, 157]), (-1,[15, 147]), (1,[17, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(-1,[134, 157]), (-1,[135, 147]), (1,[137, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨7,4,1,8,9⟩
def clause : Clause := [[(-1,[147, 789]), (-1,[478, 179]), (1,[479, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨7,5,1,6,9⟩
def clause : Clause := [[(-1,[157, 679]), (1,[567, 179]), (-1,[579, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨9,0,4,6,7⟩
def clause : Clause := [[(-1,[49, 679]), (1,[69, 479]), (-1,[79, 469])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨9,2,4,6,7⟩
def clause : Clause := [[(-1,[249, 679]), (1,[269, 479]), (-1,[279, 469])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 4 3 5 1 6
def clause : Clause := [[(-1,[135, 46]), (-1,[156, 34]), (1,[136, 45]), (-1,[356, 14])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 4 1 6 8 9
def clause : Clause := [[(1,[168, 49]), (-1,[689, 14]), (-1,[189, 46]), (-1,[169, 48])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 5 0 4 1 6
def clause : Clause := [[(-1,[14, 356]), (-1,[146, 35]), (1,[16, 345]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 5 0 4 6 7
def clause : Clause := [[(-1,[46, 357]), (-1,[467, 35]), (1,[67, 345]), (-1,[47, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 4 1 2 6 7 9
def clause : Clause := [[(1,[267, 149]), (-1,[679, 124]), (-1,[279, 146]), (-1,[269, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 4 9 0 2 5 7
def clause : Clause := [[(-1,[25, 479]), (1,[257, 49]), (-1,[57, 249]), (-1,[27, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 6 9 4 5 1 7
def clause : Clause := [[(-1,[145, 679]), (-1,[157, 469]), (-1,[147, 569]), (1,[457, 169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,4,6,7)
def clause : Clause := [[(-1,[46]), (-1,[67]), (1,[47]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (-1,[279]), (1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (3,4,5,6)
def clause : Clause := [[(1,[345]), (-1,[356]), (-1,[346]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (4,1,6,8)
def clause : Clause := [[(-1,[146]), (-1,[468]), (1,[148]), (-1,[168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C38

namespace C39
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C39

namespace C40
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C40

namespace C41
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.plucker ⟨4,0,3,6,7⟩
def clause : Clause := [[(-1,[34, 467]), (-1,[46, 347]), (1,[47, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.plucker ⟨4,0,3,7,8⟩
def clause : Clause := [[(-1,[34, 478]), (-1,[47, 348]), (1,[48, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.plucker ⟨4,0,6,7,9⟩
def clause : Clause := [[(-1,[46, 479]), (1,[47, 469]), (-1,[49, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.plucker ⟨5,0,3,1,6⟩
def clause : Clause := [[(-1,[35, 156]), (-1,[15, 356]), (1,[56, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.plucker ⟨5,0,3,6,9⟩
def clause : Clause := [[(-1,[35, 569]), (1,[56, 359]), (-1,[59, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.plucker ⟨1,4,7,8,9⟩
def clause : Clause := [[(-1,[147, 189]), (-1,[148, 179]), (1,[149, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.six 0 4 3 5 6 9
def clause : Clause := [[(-1,[356, 49]), (-1,[569, 34]), (1,[369, 45]), (-1,[359, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.six 4 1 0 6 7 9
def clause : Clause := [[(1,[67, 149]), (-1,[679, 14]), (-1,[79, 146]), (-1,[69, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.six 4 1 5 6 7 9
def clause : Clause := [[(1,[567, 149]), (-1,[679, 145]), (-1,[579, 146]), (-1,[569, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.six 1 7 0 3 5 6
def clause : Clause := [[(-1,[35, 167]), (-1,[356, 17]), (1,[56, 137]), (-1,[36, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.six 6 9 0 3 5 7
def clause : Clause := [[(-1,[35, 679]), (1,[357, 69]), (-1,[57, 369]), (-1,[37, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.six 7 9 0 2 4 1
def clause : Clause := [[(-1,[24, 179]), (1,[124, 79]), (-1,[14, 279]), (-1,[12, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(1,[45]), (-1,[56]), (-1,[46]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (0,4,5) 6
def clause : Clause := [[(1,[45]), (-1,[46]), (-1,[456]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨4,0,3,1,8⟩
def clause : Clause := [[(-1,[34, 148]), (-1,[14, 348]), (1,[48, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 7 9 0 4 1 6
def clause : Clause := [[(-1,[14, 679]), (-1,[146, 79]), (1,[16, 479]), (-1,[46, 179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    signed_clause hs C38.terms (by simpa [C38.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C39.terms (by
      have h := p.upper_area.1
      norm_num [C39.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C40.terms (by
      have h := p.upper_area.2
      norm_num [C40.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [53, 49, 33], ⟨14, true, (28361/62500)⟩⟩, ⟨.polynomial 0, [13, 54, 34], ⟨16, false, (134087/250000)⟩⟩, ⟨.polynomial 1, [55, 48, 32], ⟨47, true, (7703/25000)⟩⟩, ⟨.polynomial 2, [14, 56, 31], ⟨69, false, (639017/1000000)⟩⟩, ⟨.polynomial 3, [55, 52, 28], ⟨15, true, (8821/31250)⟩⟩, ⟨.polynomial 4, [40, 37, 29], ⟨145, true, (145837/500000)⟩⟩, ⟨.polynomial 5, [8, 38, 24], ⟨479, false, (237131/1000000)⟩⟩, ⟨.polynomial 6, [64, 40, 60, 46, 19], ⟨346, true, (19891/200000)⟩⟩]
def state0 : List Endpoint := [⟨346, true, (19891/200000)⟩, ⟨479, false, (237131/1000000)⟩, ⟨145, true, (145837/500000)⟩, ⟨15, true, (8821/31250)⟩, ⟨69, false, (639017/1000000)⟩, ⟨47, true, (7703/25000)⟩, ⟨16, false, (134087/250000)⟩, ⟨14, true, (28361/62500)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [65, 34, 60, 46, 12], ⟨48, true, (204513/1000000)⟩⟩, ⟨.polynomial 8, [63, 42, 62, 3, 21], ⟨456, true, (11747/125000)⟩⟩, ⟨.polynomial 9, [63, 41, 62, 43, 22], ⟨469, true, (12527/100000)⟩⟩, ⟨.polynomial 10, [67, 35, 62, 48, 21], ⟨357, true, (35367/200000)⟩⟩, ⟨.polynomial 11, [11, 36, 7, 44, 15], ⟨17, true, (33333/250000)⟩⟩, ⟨.polynomial 12, [52, 37, 50, 45, 16], ⟨137, true, (184957/1000000)⟩⟩, ⟨.polynomial 13, [46, 28, 41, 32, 7], ⟨178, true, (72947/500000)⟩⟩, ⟨.polynomial 14, [39, 31, 36, 35, 15], ⟨567, true, (110657/1000000)⟩⟩]
def state1 : List Endpoint := [⟨567, true, (110657/1000000)⟩, ⟨178, true, (72947/500000)⟩, ⟨137, true, (184957/1000000)⟩, ⟨17, true, (33333/250000)⟩, ⟨357, true, (35367/200000)⟩, ⟨469, true, (12527/100000)⟩, ⟨456, true, (11747/125000)⟩, ⟨48, true, (204513/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [68, 32, 61, 5, 12], ⟨479, true, (119233/1000000)⟩⟩, ⟨.polynomial 16, [59, 33, 57, 6, 10], ⟨269, true, (80327/250000)⟩⟩, ⟨.polynomial 17, [55, 71, 43, 75, 54, 17, 31], ⟨136, true, (252683/1000000)⟩⟩, ⟨.polynomial 18, [34, 18, 36, 72, 38, 10, 30], ⟨168, true, (151763/1000000)⟩⟩, ⟨.polynomial 19, [19, 56, 53, 76, 73, 57, 25], ⟨16, true, (311887/1000000)⟩⟩, ⟨.polynomial 20, [74, 9, 51, 77, 18, 57, 26], ⟨67, true, (208307/1000000)⟩⟩, ⟨.polynomial 21, [38, 65, 62, 55, 4, 54, 24], ⟨267, true, (55301/250000)⟩⟩, ⟨.polynomial 22, [84, 6, 74, 65, 82, 57, 34], ⟨257, true, (116067/1000000)⟩⟩]
def state2 : List Endpoint := [⟨257, true, (116067/1000000)⟩, ⟨267, true, (55301/250000)⟩, ⟨67, true, (208307/1000000)⟩, ⟨16, true, (311887/1000000)⟩, ⟨168, true, (151763/1000000)⟩, ⟨136, true, (252683/1000000)⟩, ⟨269, true, (80327/250000)⟩, ⟨479, true, (119233/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [18, 40, 48, 13, 56, 46, 25], ⟨457, true, (125527/1000000)⟩⟩, ⟨.polynomial 24, [78, 4, 58], ⟨14, true, (497887/1000000)⟩⟩, ⟨.polynomial 25, [79, 4, 56], ⟨47, true, (394307/1000000)⟩⟩, ⟨.polynomial 26, [38, 72, 10], ⟨47, false, (38299/62500)⟩⟩, ⟨.polynomial 27, [79, 15, 52], ⟨15, true, (79833/250000)⟩⟩, ⟨.polynomial 28, [7, 74, 45], ⟨69, true, (394307/1000000)⟩⟩, ⟨.polynomial 29, [36, 70, 13], ⟨247, false, (655399/1000000)⟩⟩, ⟨.polynomial 30, [7, 71, 52], ⟨259, true, (302067/1000000)⟩⟩]
def state3 : List Endpoint := [⟨259, true, (302067/1000000)⟩, ⟨247, false, (655399/1000000)⟩, ⟨69, true, (394307/1000000)⟩, ⟨15, true, (79833/250000)⟩, ⟨47, false, (38299/62500)⟩, ⟨47, true, (394307/1000000)⟩, ⟨14, true, (497887/1000000)⟩, ⟨457, true, (125527/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [9, 72, 48], ⟨269, true, (101801/250000)⟩⟩, ⟨.polynomial 32, [25, 69, 23], ⟨345, true, (286431/1000000)⟩⟩, ⟨.polynomial 33, [9, 66, 58], ⟨145, true, (311527/1000000)⟩⟩, ⟨.polynomial 34, [68, 64, 15], ⟨148, true, (337763/1000000)⟩⟩, ⟨.polynomial 35, [68, 19, 54], ⟨149, true, (305233/1000000)⟩⟩, ⟨.polynomial 36, [61, 21, 57], ⟨156, true, (296657/1000000)⟩⟩, ⟨.polynomial 37, [23, 56, 52], ⟨189, true, (165947/500000)⟩⟩, ⟨.polynomial 38, [10], ⟨13, true, (79833/250000)⟩⟩]
def state4 : List Endpoint := [⟨13, true, (79833/250000)⟩, ⟨189, true, (165947/500000)⟩, ⟨156, true, (296657/1000000)⟩, ⟨149, true, (305233/1000000)⟩, ⟨148, true, (337763/1000000)⟩, ⟨145, true, (311527/1000000)⟩, ⟨345, true, (286431/1000000)⟩, ⟨269, true, (101801/250000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [5], ⟨134, false, (688473/1000000)⟩⟩, ⟨.polynomial 40, [7], ⟨135, false, (713569/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 0,9, false⟩, [54, 75, 21, 95, 53, 89], ⟨69, false, (600607/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,9, false⟩, [55, 76, 22, 96, 101, 49, 84], ⟨269, false, (306703/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 4,5, false⟩, [56, 77, 23, 97, 98, 9], ⟨456, true, (24133/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 4,9, false⟩, [57, 78, 24, 98, 97, 8], ⟨469, true, (16081/125000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 1,9, false⟩, [58, 79, 25, 99, 55, 48], ⟨169, false, (71557/200000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 0,5, false⟩, [19, 77, 25, 100, 60, 98], ⟨56, false, (466449/1000000)⟩⟩]
def state5 : List Endpoint := [⟨56, false, (466449/1000000)⟩, ⟨169, false, (71557/200000)⟩, ⟨469, true, (16081/125000)⟩, ⟨456, true, (24133/250000)⟩, ⟨269, false, (306703/500000)⟩, ⟨69, false, (600607/1000000)⟩, ⟨135, false, (713569/1000000)⟩, ⟨134, false, (688473/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨56, false, (466449/1000000)⟩, ⟨169, false, (71557/200000)⟩, ⟨469, true, (16081/125000)⟩, ⟨456, true, (24133/250000)⟩, ⟨269, false, (306703/500000)⟩, ⟨69, false, (600607/1000000)⟩, ⟨135, false, (713569/1000000)⟩, ⟨134, false, (688473/1000000)⟩, ⟨13, true, (79833/250000)⟩, ⟨189, true, (165947/500000)⟩, ⟨156, true, (296657/1000000)⟩, ⟨148, true, (337763/1000000)⟩, ⟨145, true, (311527/1000000)⟩, ⟨269, true, (101801/250000)⟩, ⟨259, true, (302067/1000000)⟩, ⟨247, false, (655399/1000000)⟩, ⟨69, true, (394307/1000000)⟩, ⟨15, true, (79833/250000)⟩, ⟨47, true, (394307/1000000)⟩, ⟨14, true, (497887/1000000)⟩, ⟨267, true, (55301/250000)⟩, ⟨67, true, (208307/1000000)⟩, ⟨136, true, (252683/1000000)⟩, ⟨137, true, (184957/1000000)⟩, ⟨17, true, (33333/250000)⟩, ⟨357, true, (35367/200000)⟩, ⟨346, true, (19891/200000)⟩, ⟨16, false, (134087/250000)⟩, ⟨149, false, (105782623461/250000000000)⟩, ⟨145, false, (128349583603/250000000000)⟩, ⟨345, false, (458339/1000000)⟩, ⟨249, false, (17352623191/20000000000)⟩, ⟨246, false, (127359890457/500000000000)⟩, ⟨124, false, (207182603401/250000000000)⟩, ⟨15, false, (142433120401/250000000000)⟩, ⟨49, false, (825016353523/1000000000000)⟩, ⟨14, false, (180587/250000)⟩, ⟨45, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (541661/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (74015916819/125000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (17530356939/40000000000)⟩, ⟨36, true, (234565087563/1000000000000)⟩, ⟨35, true, (541661/1000000)⟩, ⟨34, true, (293104303287/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (36889894449/200000000000)⟩, ⟨24, true, (86252728991/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 16, 17, 18, 19, 21, 22, 25, 26, 29, 34, 35, 36, 40, 46, 50, 51, 53, 54, 55, 56, 58, 59, 60, 61, 62, 63, 64, 66, 67, 68, 69, 71, 72, 75, 77, 78, 80, 81, 82, 84, 85, 86, 88, 90, 91, 92, 93, 98, 99, 100, 101, 102, 103, 104, 105, 108, 109, 110, 111] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,4,9), 6, 2,4, false⟩, [35, 2, 16, 64, 71, 57], ⟨246, true, (10513/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,6, false⟩, [35, 47, 25, 63, 67, 54, 23], ⟨367, true, (71087/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [7, 42, 62, 23, 67, 5, 54], ⟨457, true, (147007/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,9, false⟩, [8, 43, 63, 24, 66, 5], ⟨479, true, (127381/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [19, 53, 24, 3, 18, 56, 48], ⟨569, true, (61333/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 2,4, true⟩, [9, 45, 61, 25, 37, 36], ⟨247, false, (643163/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [36, 9, 59, 32, 14, 25, 23], ⟨16, true, (355561/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,4, true⟩, [13, 53, 30, 32, 75, 44, 43], ⟨47, false, (581619/1000000)⟩⟩]
def state6 : List Endpoint := [⟨47, false, (581619/1000000)⟩, ⟨16, true, (355561/1000000)⟩, ⟨247, false, (643163/1000000)⟩, ⟨569, true, (61333/500000)⟩, ⟨479, true, (127381/1000000)⟩, ⟨457, true, (147007/1000000)⟩, ⟨367, true, (71087/500000)⟩, ⟨246, true, (10513/100000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [37, 54, 58, 5, 79, 78, 77], ⟨27, true, (123967/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [38, 55, 59, 6, 77, 76, 17], ⟨37, true, (345639/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [39, 56, 60, 7, 29, 27], ⟨17, true, (29607/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [40, 57, 61, 8, 41, 18], ⟨347, false, (65259/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 1,8, false⟩, [40, 53, 8, 62, 23, 21], ⟨178, true, (9199/62500)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [14, 53, 54, 56, 25, 16, 65], ⟨457, true, (471/3125)⟩⟩, ⟨.polynomial 0, [78, 7, 65], ⟨14, true, (541561/1000000)⟩⟩, ⟨.polynomial 3, [77, 4, 61], ⟨15, true, (66807/200000)⟩⟩]
def state7 : List Endpoint := [⟨15, true, (66807/200000)⟩, ⟨14, true, (541561/1000000)⟩, ⟨457, true, (471/3125)⟩, ⟨178, true, (9199/62500)⟩, ⟨347, false, (65259/125000)⟩, ⟨17, true, (29607/200000)⟩, ⟨37, true, (345639/1000000)⟩, ⟨27, true, (123967/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 41, [42, 14, 65], ⟨347, true, (334629/1000000)⟩⟩, ⟨.polynomial 4, [3, 67, 63], ⟨145, true, (4209/12500)⟩⟩, ⟨.polynomial 42, [5, 59, 56], ⟨189, true, (5206/15625)⟩⟩, ⟨.polynomial 43, [87, 68, 83, 2, 11], ⟨346, true, (100373/1000000)⟩⟩, ⟨.polynomial 44, [88, 67, 38, 75, 8], ⟨48, true, (113439/500000)⟩⟩, ⟨.polynomial 8, [86, 72, 85, 3, 57], ⟨456, true, (1559/15625)⟩⟩, ⟨.polynomial 45, [86, 18, 85, 71, 14], ⟨469, true, (131337/1000000)⟩⟩, ⟨.polynomial 46, [90, 33, 7, 76, 29], ⟨56, true, (268723/1000000)⟩⟩]
def state8 : List Endpoint := [⟨56, true, (268723/1000000)⟩, ⟨469, true, (131337/1000000)⟩, ⟨456, true, (1559/15625)⟩, ⟨48, true, (113439/500000)⟩, ⟨346, true, (100373/1000000)⟩, ⟨189, true, (5206/15625)⟩, ⟨145, true, (4209/12500)⟩, ⟨347, true, (334629/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 47, [91, 19, 85, 77, 24], ⟨359, true, (198071/1000000)⟩⟩, ⟨.polynomial 11, [10, 71, 9, 75, 54], ⟨17, true, (15861/100000)⟩⟩, ⟨.polynomial 48, [76, 7, 37, 67, 54], ⟨178, true, (147467/1000000)⟩⟩, ⟨.polynomial 15, [90, 67, 87, 4, 32], ⟨479, true, (127797/1000000)⟩⟩, ⟨.polynomial 17, [82, 92, 38, 96, 81, 13, 65], ⟨136, true, (17001/62500)⟩⟩, ⟨.polynomial 49, [82, 92, 24, 97, 4, 93, 66], ⟨369, true, (86171/500000)⟩⟩, ⟨.polynomial 18, [69, 15, 11, 94, 72, 9, 65], ⟨168, true, (17533/100000)⟩⟩, ⟨.polynomial 50, [71, 16, 91, 82, 47, 81, 59], ⟨67, true, (45227/200000)⟩⟩]
def state9 : List Endpoint := [⟨67, true, (45227/200000)⟩, ⟨168, true, (17533/100000)⟩, ⟨369, true, (86171/500000)⟩, ⟨136, true, (17001/62500)⟩, ⟨479, true, (127797/1000000)⟩, ⟨178, true, (147467/1000000)⟩, ⟨17, true, (15861/100000)⟩, ⟨359, true, (198071/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨67, true, (45227/200000)⟩, ⟨168, true, (17533/100000)⟩, ⟨369, true, (86171/500000)⟩, ⟨136, true, (17001/62500)⟩, ⟨479, true, (127797/1000000)⟩, ⟨178, true, (147467/1000000)⟩, ⟨17, true, (15861/100000)⟩, ⟨56, true, (268723/1000000)⟩, ⟨469, true, (131337/1000000)⟩, ⟨456, true, (1559/15625)⟩, ⟨346, true, (100373/1000000)⟩, ⟨145, true, (4209/12500)⟩, ⟨14, true, (541561/1000000)⟩, ⟨37, true, (345639/1000000)⟩, ⟨27, true, (123967/1000000)⟩, ⟨47, false, (581619/1000000)⟩, ⟨16, true, (355561/1000000)⟩, ⟨247, false, (643163/1000000)⟩, ⟨569, true, (61333/500000)⟩, ⟨367, true, (71087/500000)⟩, ⟨56, false, (466449/1000000)⟩, ⟨169, false, (71557/200000)⟩, ⟨69, false, (600607/1000000)⟩, ⟨269, true, (101801/250000)⟩, ⟨16, false, (134087/250000)⟩, ⟨149, false, (105782623461/250000000000)⟩, ⟨145, false, (128349583603/250000000000)⟩, ⟨345, false, (458339/1000000)⟩, ⟨249, false, (17352623191/20000000000)⟩, ⟨124, false, (207182603401/250000000000)⟩, ⟨15, false, (142433120401/250000000000)⟩, ⟨49, false, (825016353523/1000000000000)⟩, ⟨14, false, (180587/250000)⟩, ⟨45, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (541661/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (74015916819/125000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (234565087563/1000000000000)⟩, ⟨35, true, (541661/1000000)⟩, ⟨34, true, (293104303287/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (36889894449/200000000000)⟩, ⟨24, true, (86252728991/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 14, 17, 22, 23, 24, 25, 26, 27, 30, 32, 33, 37, 45, 59, 60, 61, 62, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.polynomial 21, [36, 53, 51, 46, 23, 45, 25], ⟨267, true, (240083/1000000)⟩⟩, ⟨.polynomial 51, [37, 12, 41, 47, 19, 46, 26], ⟨567, true, (121409/1000000)⟩⟩, ⟨.polynomial 22, [64, 6, 57, 54, 16, 49, 33], ⟨257, true, (120777/1000000)⟩⟩, ⟨.polynomial 52, [62, 42, 51, 9, 61, 45, 23], ⟨137, true, (93193/500000)⟩⟩, ⟨.polynomial 53, [63, 40, 59, 6, 17, 22, 26], ⟨357, true, (3623/20000)⟩⟩, ⟨.polynomial 23, [16, 41, 47, 13, 50, 23, 26], ⟨457, true, (38387/250000)⟩⟩, ⟨.polynomial 54, [69, 43, 18, 57, 67, 10, 35], ⟨79, true, (94473/1000000)⟩⟩, ⟨.polynomial 55, [64, 14, 16], ⟨45, true, (461499/1000000)⟩⟩]
def state10 : List Endpoint := [⟨45, true, (461499/1000000)⟩, ⟨79, true, (94473/1000000)⟩, ⟨457, true, (38387/250000)⟩, ⟨357, true, (3623/20000)⟩, ⟨137, true, (93193/500000)⟩, ⟨257, true, (120777/1000000)⟩, ⟨567, true, (121409/1000000)⟩, ⟨267, true, (240083/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 27, [63, 14, 50], ⟨15, true, (34461/100000)⟩⟩, ⟨.polynomial 56, [64, 2, 49], ⟨59, true, (280473/1000000)⟩⟩, ⟨.polynomial 28, [10, 3, 46], ⟨69, true, (51701/125000)⟩⟩, ⟨.polynomial 30, [8, 62, 51], ⟨259, true, (306777/1000000)⟩⟩, ⟨.polynomial 31, [11, 63, 48], ⟨269, true, (426083/1000000)⟩⟩, ⟨.polynomial 32, [23, 61, 22], ⟨345, true, (293149/1000000)⟩⟩, ⟨.polynomial 57, [24, 33, 58], ⟨347, true, (335547/1000000)⟩⟩, ⟨.polynomial 33, [9, 60, 57], ⟨145, true, (84887/250000)⟩⟩]
def state11 : List Endpoint := [⟨145, true, (84887/250000)⟩, ⟨347, true, (335547/1000000)⟩, ⟨345, true, (293149/1000000)⟩, ⟨269, true, (426083/1000000)⟩, ⟨259, true, (306777/1000000)⟩, ⟨69, true, (51701/125000)⟩, ⟨59, true, (280473/1000000)⟩, ⟨15, true, (34461/100000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 34, [62, 59, 17], ⟨148, true, (36133/100000)⟩⟩, ⟨.polynomial 36, [59, 15, 56], ⟨156, true, (307409/1000000)⟩⟩, ⟨.polynomial 37, [23, 55, 52], ⟨189, true, (333467/1000000)⟩⟩, ⟨.polynomial 38, [10], ⟨13, true, (34461/100000)⟩⟩, ⟨.polynomial 39, [4], ⟨134, false, (165113/250000)⟩⟩, ⟨.polynomial 40, [7], ⟨135, false, (706851/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 4,5, false⟩, [54, 68, 38, 79, 14, 6], ⟨456, true, (25783/250000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 0,5, false⟩, [38, 67, 23, 80, 56, 78], ⟨56, false, (45447/100000)⟩⟩]
def state12 : List Endpoint := [⟨56, false, (45447/100000)⟩, ⟨456, true, (25783/250000)⟩, ⟨135, false, (706851/1000000)⟩, ⟨134, false, (165113/250000)⟩, ⟨13, true, (34461/100000)⟩, ⟨189, true, (333467/1000000)⟩, ⟨156, true, (307409/1000000)⟩, ⟨148, true, (36133/100000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(0,4,7), 6, 3,4, false⟩, [39, 68, 24, 81, 84, 9], ⟨346, true, (2513/25000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 4,9, false⟩, [40, 69, 25, 82, 81, 29], ⟨469, true, (32851/250000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,4, false⟩, [57, 0, 15, 83, 89, 78], ⟨246, true, (52853/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,6, false⟩, [57, 69, 33, 82, 85, 75, 30], ⟨367, true, (145329/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,9, false⟩, [50, 64, 21, 28, 84, 2], ⟨479, true, (12813/100000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [46, 73, 28, 2, 17, 76, 69], ⟨569, true, (123911/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [57, 7, 78, 5, 10, 42, 21], ⟨16, true, (96143/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,4, true⟩, [9, 73, 27, 26, 91, 64, 63], ⟨47, false, (72527/125000)⟩⟩]
def state13 : List Endpoint := [⟨47, false, (72527/125000)⟩, ⟨16, true, (96143/250000)⟩, ⟨569, true, (123911/1000000)⟩, ⟨479, true, (12813/100000)⟩, ⟨367, true, (145329/1000000)⟩, ⟨246, true, (52853/500000)⟩, ⟨469, true, (32851/250000)⟩, ⟨346, true, (2513/25000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [58, 74, 77, 26, 92, 91, 12], ⟨37, true, (353533/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [59, 75, 78, 27, 45, 24], ⟨17, true, (80263/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 1,8, false⟩, [59, 71, 5, 79, 17, 15], ⟨178, true, (152709/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [56, 71, 72, 74, 19, 12, 82], ⟨457, true, (159719/1000000)⟩⟩, ⟨.polynomial 58, [93, 43, 13], ⟨45, true, (92971/200000)⟩⟩, ⟨.polynomial 0, [94, 6, 83], ⟨14, true, (142643/250000)⟩⟩, ⟨.polynomial 3, [93, 4, 80], ⟨15, true, (173263/500000)⟩⟩, ⟨.polynomial 41, [14, 11, 83], ⟨347, true, (338849/1000000)⟩⟩]
def state14 : List Endpoint := [⟨347, true, (338849/1000000)⟩, ⟨15, true, (173263/500000)⟩, ⟨14, true, (142643/250000)⟩, ⟨45, true, (92971/200000)⟩, ⟨457, true, (159719/1000000)⟩, ⟨178, true, (152709/1000000)⟩, ⟨17, true, (80263/500000)⟩, ⟨37, true, (353533/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨347, true, (338849/1000000)⟩, ⟨15, true, (173263/500000)⟩, ⟨14, true, (142643/250000)⟩, ⟨45, true, (92971/200000)⟩, ⟨457, true, (159719/1000000)⟩, ⟨178, true, (152709/1000000)⟩, ⟨37, true, (353533/1000000)⟩, ⟨47, false, (72527/125000)⟩, ⟨16, true, (96143/250000)⟩, ⟨569, true, (123911/1000000)⟩, ⟨479, true, (12813/100000)⟩, ⟨367, true, (145329/1000000)⟩, ⟨56, false, (45447/100000)⟩, ⟨135, false, (706851/1000000)⟩, ⟨134, false, (165113/250000)⟩, ⟨156, true, (307409/1000000)⟩, ⟨148, true, (36133/100000)⟩, ⟨269, true, (426083/1000000)⟩, ⟨69, true, (51701/125000)⟩, ⟨59, true, (280473/1000000)⟩, ⟨79, true, (94473/1000000)⟩, ⟨27, true, (123967/1000000)⟩, ⟨169, false, (71557/200000)⟩, ⟨69, false, (600607/1000000)⟩, ⟨16, false, (134087/250000)⟩, ⟨149, false, (105782623461/250000000000)⟩, ⟨145, false, (128349583603/250000000000)⟩, ⟨345, false, (458339/1000000)⟩, ⟨249, false, (17352623191/20000000000)⟩, ⟨124, false, (207182603401/250000000000)⟩, ⟨15, false, (142433120401/250000000000)⟩, ⟨49, false, (825016353523/1000000000000)⟩, ⟨14, false, (180587/250000)⟩, ⟨45, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (541661/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (74015916819/125000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (234565087563/1000000000000)⟩, ⟨35, true, (541661/1000000)⟩, ⟨34, true, (293104303287/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (36889894449/200000000000)⟩, ⟨24, true, (86252728991/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 16, 18, 19, 22, 23, 27, 29, 30, 33, 54, 61, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.polynomial 4, [4, 45, 42], ⟨145, true, (345719/1000000)⟩⟩, ⟨.polynomial 42, [6, 38, 35], ⟨189, true, (338709/1000000)⟩⟩, ⟨.polynomial 59, [62, 18, 4, 52, 16], ⟨48, true, (240699/1000000)⟩⟩, ⟨.polynomial 43, [63, 47, 60, 3, 10], ⟨346, true, (25323/250000)⟩⟩, ⟨.polynomial 8, [7, 50, 61, 3, 36], ⟨456, true, (52179/500000)⟩⟩, ⟨.polynomial 45, [62, 15, 61, 49, 12], ⟨469, true, (5271/40000)⟩⟩, ⟨.polynomial 46, [65, 21, 7, 54, 19], ⟨56, true, (7029/25000)⟩⟩, ⟨.polynomial 47, [66, 16, 26, 55, 19], ⟨359, true, (205077/1000000)⟩⟩]
def state15 : List Endpoint := [⟨359, true, (205077/1000000)⟩, ⟨56, true, (7029/25000)⟩, ⟨469, true, (5271/40000)⟩, ⟨456, true, (52179/500000)⟩, ⟨346, true, (25323/250000)⟩, ⟨48, true, (240699/1000000)⟩, ⟨189, true, (338709/1000000)⟩, ⟨145, true, (345719/1000000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 11, [10, 50, 9, 53, 34], ⟨17, true, (10383/62500)⟩⟩, ⟨.polynomial 48, [54, 7, 25, 46, 34], ⟨178, true, (153861/1000000)⟩⟩, ⟨.polynomial 15, [66, 46, 30, 4, 33], ⟨479, true, (32047/250000)⟩⟩, ⟨.polynomial 17, [60, 68, 26, 71, 59, 13, 44], ⟨136, true, (280493/1000000)⟩⟩, ⟨.polynomial 49, [60, 68, 21, 72, 4, 69, 45], ⟨369, true, (34763/200000)⟩⟩, ⟨.polynomial 18, [48, 15, 11, 70, 51, 10, 44], ⟨168, true, (183897/1000000)⟩⟩, ⟨.polynomial 50, [50, 16, 34, 60, 32, 59, 39], ⟨67, true, (237077/1000000)⟩⟩, ⟨.polynomial 21, [51, 68, 66, 61, 32, 60, 40], ⟨267, true, (244233/1000000)⟩⟩]
def state16 : List Endpoint := [⟨267, true, (244233/1000000)⟩, ⟨67, true, (237077/1000000)⟩, ⟨168, true, (183897/1000000)⟩, ⟨369, true, (34763/200000)⟩, ⟨136, true, (280493/1000000)⟩, ⟨479, true, (32047/250000)⟩, ⟨178, true, (153861/1000000)⟩, ⟨17, true, (10383/62500)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 51, [52, 15, 56, 62, 25, 61, 41], ⟨567, true, (6183/50000)⟩⟩, ⟨.polynomial 22, [79, 6, 72, 69, 38, 64, 48], ⟨257, true, (3777/31250)⟩⟩, ⟨.polynomial 52, [77, 57, 66, 9, 76, 60, 30], ⟨137, true, (192837/1000000)⟩⟩, ⟨.polynomial 53, [78, 55, 74, 6, 25, 28, 42], ⟨357, true, (183723/1000000)⟩⟩, ⟨.polynomial 54, [83, 57, 22, 71, 81, 9, 49], ⟨79, true, (97773/1000000)⟩⟩, ⟨.polynomial 60, [23, 57, 67, 0, 78, 58, 45], ⟨479, true, (132013/1000000)⟩⟩, ⟨.polynomial 55, [79, 15, 17], ⟨45, true, (239259/500000)⟩⟩, ⟨.polynomial 27, [78, 14, 65], ⟨15, true, (5502/15625)⟩⟩]
def state17 : List Endpoint := [⟨15, true, (5502/15625)⟩, ⟨45, true, (239259/500000)⟩, ⟨479, true, (132013/1000000)⟩, ⟨79, true, (97773/1000000)⟩, ⟨357, true, (183723/1000000)⟩, ⟨137, true, (192837/1000000)⟩, ⟨257, true, (3777/31250)⟩, ⟨567, true, (6183/50000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 56, [79, 3, 64], ⟨59, true, (283773/1000000)⟩⟩, ⟨.polynomial 28, [10, 4, 61], ⟨69, true, (8557/20000)⟩⟩, ⟨.polynomial 29, [54, 77, 4], ⟨247, false, (642619/1000000)⟩⟩, ⟨.polynomial 30, [9, 78, 67], ⟨259, true, (19179/62500)⟩⟩, ⟨.polynomial 31, [12, 79, 64], ⟨269, true, (430233/1000000)⟩⟩, ⟨.polynomial 32, [25, 77, 24], ⟨345, true, (5973/20000)⟩⟩, ⟨.polynomial 57, [26, 41, 74], ⟨347, true, (339621/1000000)⟩⟩, ⟨.polynomial 34, [77, 74, 17], ⟨148, true, (369897/1000000)⟩⟩]
def state18 : List Endpoint := [⟨148, true, (369897/1000000)⟩, ⟨347, true, (339621/1000000)⟩, ⟨345, true, (5973/20000)⟩, ⟨269, true, (430233/1000000)⟩, ⟨259, true, (19179/62500)⟩, ⟨247, false, (642619/1000000)⟩, ⟨69, true, (8557/20000)⟩, ⟨59, true, (283773/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 36, [74, 15, 71], ⟨156, true, (15483/50000)⟩⟩, ⟨.polynomial 37, [23, 70, 67], ⟨189, true, (339861/1000000)⟩⟩, ⟨.polynomial 38, [10], ⟨13, true, (5502/15625)⟩⟩, ⟨.polynomial 39, [34], ⟨134, false, (654281/1000000)⟩⟩, ⟨.polynomial 40, [6], ⟨135, false, (14027/20000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 4,5, false⟩, [69, 83, 45, 94, 14, 36], ⟨456, true, (106117/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 0,5, false⟩, [45, 82, 23, 95, 71, 93], ⟨56, false, (4539/10000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 3,4, false⟩, [46, 83, 24, 96, 99, 8], ⟨346, true, (12677/125000)⟩⟩]
def state19 : List Endpoint := [⟨346, true, (12677/125000)⟩, ⟨56, false, (4539/10000)⟩, ⟨456, true, (106117/1000000)⟩, ⟨135, false, (14027/20000)⟩, ⟨134, false, (654281/1000000)⟩, ⟨13, true, (5502/15625)⟩, ⟨189, true, (339861/1000000)⟩, ⟨156, true, (15483/50000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨346, true, (12677/125000)⟩, ⟨56, false, (4539/10000)⟩, ⟨456, true, (106117/1000000)⟩, ⟨135, false, (14027/20000)⟩, ⟨134, false, (654281/1000000)⟩, ⟨13, true, (5502/15625)⟩, ⟨189, true, (339861/1000000)⟩, ⟨156, true, (15483/50000)⟩, ⟨148, true, (369897/1000000)⟩, ⟨269, true, (430233/1000000)⟩, ⟨259, true, (19179/62500)⟩, ⟨247, false, (642619/1000000)⟩, ⟨69, true, (8557/20000)⟩, ⟨59, true, (283773/1000000)⟩, ⟨15, true, (5502/15625)⟩, ⟨479, true, (132013/1000000)⟩, ⟨79, true, (97773/1000000)⟩, ⟨357, true, (183723/1000000)⟩, ⟨137, true, (192837/1000000)⟩, ⟨267, true, (244233/1000000)⟩, ⟨67, true, (237077/1000000)⟩, ⟨136, true, (280493/1000000)⟩, ⟨17, true, (10383/62500)⟩, ⟨56, true, (7029/25000)⟩, ⟨145, true, (345719/1000000)⟩, ⟨14, true, (142643/250000)⟩, ⟨457, true, (159719/1000000)⟩, ⟨47, false, (72527/125000)⟩, ⟨27, true, (123967/1000000)⟩, ⟨169, false, (71557/200000)⟩, ⟨16, false, (134087/250000)⟩, ⟨149, false, (105782623461/250000000000)⟩, ⟨145, false, (128349583603/250000000000)⟩, ⟨345, false, (458339/1000000)⟩, ⟨249, false, (17352623191/20000000000)⟩, ⟨124, false, (207182603401/250000000000)⟩, ⟨15, false, (142433120401/250000000000)⟩, ⟨49, false, (825016353523/1000000000000)⟩, ⟨14, false, (180587/250000)⟩, ⟨45, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (541661/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (74015916819/125000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (234565087563/1000000000000)⟩, ⟨35, true, (541661/1000000)⟩, ⟨34, true, (293104303287/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (36889894449/200000000000)⟩, ⟨24, true, (86252728991/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked20 : references state19 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 24, 25, 28, 31, 33, 39, 42, 44, 47, 61, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,4,7), 6, 4,9, false⟩, [27, 50, 20, 63, 62, 15], ⟨469, true, (132397/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 0,9, false⟩, [38, 0, 13, 64, 38], ⟨69, false, (29981/50000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,4, false⟩, [39, 1, 14, 65, 71, 60], ⟨246, true, (52957/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,6, false⟩, [39, 51, 25, 64, 67, 57, 24], ⟨367, true, (146713/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [15, 54, 23, 1, 14, 57, 50], ⟨569, true, (2479/20000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [38, 7, 59, 5, 10, 30, 19], ⟨16, true, (396451/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,4, true⟩, [9, 54, 24, 23, 72, 45, 44], ⟨47, false, (144701/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [39, 55, 58, 33, 73, 72, 12], ⟨37, true, (356491/1000000)⟩⟩]
def state20 : List Endpoint := [⟨37, true, (356491/1000000)⟩, ⟨47, false, (144701/250000)⟩, ⟨16, true, (396451/1000000)⟩, ⟨569, true, (2479/20000)⟩, ⟨367, true, (146713/1000000)⟩, ⟨246, true, (52957/500000)⟩, ⟨69, false, (29981/50000)⟩, ⟨469, true, (132397/1000000)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [40, 56, 59, 34, 33, 22], ⟨17, true, (167143/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 1,8, false⟩, [40, 52, 24, 60, 17, 15], ⟨178, true, (155997/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [39, 52, 53, 55, 34, 12, 63], ⟨457, true, (162099/1000000)⟩⟩, ⟨.polynomial 58, [74, 34, 13], ⟨45, true, (480277/1000000)⟩⟩, ⟨.polynomial 0, [75, 6, 64], ⟨14, true, (582451/1000000)⟩⟩, ⟨.polynomial 3, [74, 4, 61], ⟨15, true, (353143/1000000)⟩⟩, ⟨.polynomial 41, [14, 10, 64], ⟨347, true, (341129/1000000)⟩⟩, ⟨.polynomial 4, [4, 66, 63], ⟨145, true, (348099/1000000)⟩⟩]
def state21 : List Endpoint := [⟨145, true, (348099/1000000)⟩, ⟨347, true, (341129/1000000)⟩, ⟨15, true, (353143/1000000)⟩, ⟨14, true, (582451/1000000)⟩, ⟨45, true, (480277/1000000)⟩, ⟨457, true, (162099/1000000)⟩, ⟨178, true, (155997/1000000)⟩, ⟨17, true, (167143/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 42, [6, 59, 56], ⟨189, true, (341997/1000000)⟩⟩, ⟨.polynomial 59, [83, 25, 4, 73, 21], ⟨48, true, (15531/62500)⟩⟩, ⟨.polynomial 43, [84, 68, 81, 3, 11], ⟨346, true, (50953/500000)⟩⟩, ⟨.polynomial 8, [7, 71, 82, 3, 57], ⟨456, true, (2133/20000)⟩⟩, ⟨.polynomial 46, [85, 27, 6, 74, 23], ⟨56, true, (285981/1000000)⟩⟩, ⟨.polynomial 47, [86, 16, 34, 75, 22], ⟨359, true, (103029/500000)⟩⟩, ⟨.polynomial 11, [9, 70, 8, 73, 54], ⟨17, true, (169479/1000000)⟩⟩, ⟨.polynomial 48, [74, 6, 31, 66, 54], ⟨178, true, (156467/1000000)⟩⟩]
def state22 : List Endpoint := [⟨178, true, (156467/1000000)⟩, ⟨17, true, (169479/1000000)⟩, ⟨359, true, (103029/500000)⟩, ⟨56, true, (285981/1000000)⟩, ⟨456, true, (2133/20000)⟩, ⟨346, true, (50953/500000)⟩, ⟨48, true, (15531/62500)⟩, ⟨189, true, (341997/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 17, [79, 87, 31, 90, 78, 11, 63], ⟨136, true, (5661/20000)⟩⟩, ⟨.polynomial 49, [79, 87, 20, 91, 3, 88, 64], ⟨369, true, (43491/250000)⟩⟩, ⟨.polynomial 18, [67, 13, 9, 89, 70, 8, 63], ⟨168, true, (188243/1000000)⟩⟩, ⟨.polynomial 50, [69, 14, 43, 79, 39, 78, 58], ⟨67, true, (243543/1000000)⟩⟩, ⟨.polynomial 21, [70, 87, 85, 80, 37, 79, 59], ⟨267, true, (49029/200000)⟩⟩, ⟨.polynomial 51, [71, 13, 75, 81, 24, 80, 60], ⟨567, true, (3881/31250)⟩⟩, ⟨.polynomial 22, [98, 45, 91, 88, 58, 83, 67], ⟨257, true, (121719/1000000)⟩⟩, ⟨.polynomial 52, [96, 76, 85, 8, 95, 79, 32], ⟨137, true, (96883/500000)⟩⟩]
def state23 : List Endpoint := [⟨137, true, (96883/500000)⟩, ⟨257, true, (121719/1000000)⟩, ⟨567, true, (3881/31250)⟩, ⟨267, true, (49029/200000)⟩, ⟨67, true, (243543/1000000)⟩, ⟨168, true, (188243/1000000)⟩, ⟨369, true, (43491/250000)⟩, ⟨136, true, (5661/20000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨137, true, (96883/500000)⟩, ⟨257, true, (121719/1000000)⟩, ⟨567, true, (3881/31250)⟩, ⟨267, true, (49029/200000)⟩, ⟨67, true, (243543/1000000)⟩, ⟨168, true, (188243/1000000)⟩, ⟨369, true, (43491/250000)⟩, ⟨136, true, (5661/20000)⟩, ⟨178, true, (156467/1000000)⟩, ⟨17, true, (169479/1000000)⟩, ⟨56, true, (285981/1000000)⟩, ⟨456, true, (2133/20000)⟩, ⟨346, true, (50953/500000)⟩, ⟨145, true, (348099/1000000)⟩, ⟨14, true, (582451/1000000)⟩, ⟨457, true, (162099/1000000)⟩, ⟨37, true, (356491/1000000)⟩, ⟨47, false, (144701/250000)⟩, ⟨16, true, (396451/1000000)⟩, ⟨569, true, (2479/20000)⟩, ⟨367, true, (146713/1000000)⟩, ⟨69, false, (29981/50000)⟩, ⟨479, true, (132013/1000000)⟩, ⟨27, true, (123967/1000000)⟩, ⟨169, false, (71557/200000)⟩, ⟨16, false, (134087/250000)⟩, ⟨149, false, (105782623461/250000000000)⟩, ⟨145, false, (128349583603/250000000000)⟩, ⟨345, false, (458339/1000000)⟩, ⟨249, false, (17352623191/20000000000)⟩, ⟨124, false, (207182603401/250000000000)⟩, ⟨15, false, (142433120401/250000000000)⟩, ⟨49, false, (825016353523/1000000000000)⟩, ⟨14, false, (180587/250000)⟩, ⟨45, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (541661/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (74015916819/125000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (234565087563/1000000000000)⟩, ⟨35, true, (541661/1000000)⟩, ⟨34, true, (293104303287/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (36889894449/200000000000)⟩, ⟨24, true, (86252728991/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 16, 19, 21, 24, 25, 26, 27, 28, 30, 47, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.polynomial 53, [60, 37, 56, 6, 16, 19, 21], ⟨357, true, (184683/1000000)⟩⟩, ⟨.polynomial 54, [65, 39, 15, 53, 63, 23, 31], ⟨79, true, (19907/200000)⟩⟩, ⟨.polynomial 60, [16, 39, 49, 0, 60, 40, 27], ⟨479, true, (67189/500000)⟩⟩, ⟨.polynomial 55, [61, 13, 14], ⟨45, true, (485631/1000000)⟩⟩, ⟨.polynomial 27, [60, 13, 47], ⟨15, true, (355479/1000000)⟩⟩, ⟨.polynomial 56, [61, 3, 46], ⟨59, true, (57107/200000)⟩⟩, ⟨.polynomial 28, [10, 4, 43], ⟨69, true, (218039/500000)⟩⟩, ⟨.polynomial 29, [36, 59, 4], ⟨247, false, (320127/500000)⟩⟩]
def state24 : List Endpoint := [⟨247, false, (320127/500000)⟩, ⟨69, true, (218039/500000)⟩, ⟨59, true, (57107/200000)⟩, ⟨15, true, (355479/1000000)⟩, ⟨45, true, (485631/1000000)⟩, ⟨479, true, (67189/500000)⟩, ⟨79, true, (19907/200000)⟩, ⟨357, true, (184683/1000000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 30, [9, 60, 49], ⟨259, true, (307719/1000000)⟩⟩, ⟨.polynomial 31, [12, 61, 46], ⟨269, true, (86229/200000)⟩⟩, ⟨.polynomial 32, [22, 59, 21], ⟨345, true, (75389/250000)⟩⟩, ⟨.polynomial 57, [23, 31, 56], ⟨347, true, (341619/1000000)⟩⟩, ⟨.polynomial 34, [59, 56, 17], ⟨148, true, (374243/1000000)⟩⟩, ⟨.polynomial 36, [56, 15, 53], ⟨156, true, (19387/62500)⟩⟩, ⟨.polynomial 37, [22, 52, 49], ⟨189, true, (342467/1000000)⟩⟩, ⟨.polynomial 38, [10], ⟨13, true, (355479/1000000)⟩⟩]
def state25 : List Endpoint := [⟨13, true, (355479/1000000)⟩, ⟨189, true, (342467/1000000)⟩, ⟨156, true, (19387/62500)⟩, ⟨148, true, (374243/1000000)⟩, ⟨347, true, (341619/1000000)⟩, ⟨345, true, (75389/250000)⟩, ⟨269, true, (86229/200000)⟩, ⟨259, true, (307719/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 39, [29], ⟨134, false, (651901/1000000)⟩⟩, ⟨.polynomial 40, [6], ⟨135, false, (174611/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 4,5, false⟩, [51, 65, 36, 76, 14, 31], ⟨456, true, (5367/50000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 0,5, false⟩, [36, 64, 23, 77, 53, 75], ⟨56, false, (18133/40000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 3,4, false⟩, [37, 65, 24, 78, 81, 8], ⟨346, true, (3187/31250)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 4,9, false⟩, [38, 66, 25, 79, 78, 18], ⟨469, true, (1331/10000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 0,9, false⟩, [54, 0, 15, 80, 54], ⟨69, false, (598917/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,4, false⟩, [55, 1, 16, 81, 87, 76], ⟨246, true, (106061/1000000)⟩⟩]
def state26 : List Endpoint := [⟨246, true, (106061/1000000)⟩, ⟨69, false, (598917/1000000)⟩, ⟨469, true, (1331/10000)⟩, ⟨346, true, (3187/31250)⟩, ⟨56, false, (18133/40000)⟩, ⟨456, true, (5367/50000)⟩, ⟨135, false, (174611/250000)⟩, ⟨134, false, (651901/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 3,6, false⟩, [55, 67, 33, 80, 83, 73, 31], ⟨367, true, (147131/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [17, 70, 28, 1, 16, 73, 66], ⟨569, true, (31047/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [54, 7, 75, 5, 10, 40, 21], ⟨16, true, (401533/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,4, true⟩, [9, 70, 27, 26, 88, 61, 60], ⟨47, false, (144541/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [55, 71, 74, 43, 89, 88, 12], ⟨37, true, (357823/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [56, 72, 75, 44, 43, 24], ⟨17, true, (84951/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 1,8, false⟩, [56, 68, 27, 76, 17, 15], ⟨178, true, (6301/40000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [55, 68, 69, 71, 44, 12, 79], ⟨457, true, (32607/200000)⟩⟩]
def state27 : List Endpoint := [⟨457, true, (32607/200000)⟩, ⟨178, true, (6301/40000)⟩, ⟨17, true, (84951/500000)⟩, ⟨37, true, (357823/1000000)⟩, ⟨47, false, (144541/250000)⟩, ⟨16, true, (401533/1000000)⟩, ⟨569, true, (31047/250000)⟩, ⟨367, true, (147131/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨457, true, (32607/200000)⟩, ⟨178, true, (6301/40000)⟩, ⟨17, true, (84951/500000)⟩, ⟨37, true, (357823/1000000)⟩, ⟨47, false, (144541/250000)⟩, ⟨16, true, (401533/1000000)⟩, ⟨569, true, (31047/250000)⟩, ⟨367, true, (147131/1000000)⟩, ⟨69, false, (598917/1000000)⟩, ⟨346, true, (3187/31250)⟩, ⟨56, false, (18133/40000)⟩, ⟨456, true, (5367/50000)⟩, ⟨135, false, (174611/250000)⟩, ⟨134, false, (651901/1000000)⟩, ⟨156, true, (19387/62500)⟩, ⟨148, true, (374243/1000000)⟩, ⟨269, true, (86229/200000)⟩, ⟨69, true, (218039/500000)⟩, ⟨59, true, (57107/200000)⟩, ⟨479, true, (67189/500000)⟩, ⟨79, true, (19907/200000)⟩, ⟨56, true, (285981/1000000)⟩, ⟨27, true, (123967/1000000)⟩, ⟨169, false, (71557/200000)⟩, ⟨16, false, (134087/250000)⟩, ⟨149, false, (105782623461/250000000000)⟩, ⟨145, false, (128349583603/250000000000)⟩, ⟨345, false, (458339/1000000)⟩, ⟨249, false, (17352623191/20000000000)⟩, ⟨124, false, (207182603401/250000000000)⟩, ⟨15, false, (142433120401/250000000000)⟩, ⟨49, false, (825016353523/1000000000000)⟩, ⟨14, false, (180587/250000)⟩, ⟨45, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (541661/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (74015916819/125000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (234565087563/1000000000000)⟩, ⟨35, true, (541661/1000000)⟩, ⟨34, true, (293104303287/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (36889894449/200000000000)⟩, ⟨24, true, (86252728991/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 12, 13, 14, 15, 18, 19, 22, 25, 26, 29, 30, 42, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 58, [57, 21, 11], ⟨45, true, (486321/1000000)⟩⟩, ⟨.polynomial 0, [58, 6, 47], ⟨14, true, (587533/1000000)⟩⟩, ⟨.polynomial 3, [57, 4, 44], ⟨15, true, (177951/500000)⟩⟩, ⟨.polynomial 41, [12, 10, 47], ⟨347, true, (68423/200000)⟩⟩, ⟨.polynomial 4, [4, 49, 46], ⟨145, true, (69807/200000)⟩⟩, ⟨.polynomial 42, [6, 42, 39], ⟨189, true, (13741/40000)⟩⟩, ⟨.polynomial 59, [66, 21, 4, 56, 19], ⟨48, true, (126041/500000)⟩⟩, ⟨.polynomial 43, [67, 51, 64, 3, 11], ⟨346, true, (102177/1000000)⟩⟩]
def state28 : List Endpoint := [⟨346, true, (102177/1000000)⟩, ⟨48, true, (126041/500000)⟩, ⟨189, true, (13741/40000)⟩, ⟨145, true, (69807/200000)⟩, ⟨347, true, (68423/200000)⟩, ⟨15, true, (177951/500000)⟩, ⟨14, true, (587533/1000000)⟩, ⟨45, true, (486321/1000000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 8, [7, 54, 65, 3, 40], ⟨456, true, (107549/1000000)⟩⟩, ⟨.polynomial 46, [68, 23, 6, 57, 21], ⟨56, true, (287951/1000000)⟩⟩, ⟨.polynomial 47, [69, 16, 28, 58, 20], ⟨359, true, (41393/200000)⟩⟩, ⟨.polynomial 11, [9, 53, 8, 56, 37], ⟨17, true, (170899/1000000)⟩⟩, ⟨.polynomial 48, [57, 6, 27, 49, 37], ⟨178, true, (78879/500000)⟩⟩, ⟨.polynomial 17, [62, 70, 27, 73, 61, 11, 46], ⟨136, true, (283961/1000000)⟩⟩, ⟨.polynomial 49, [62, 70, 20, 74, 3, 71, 47], ⟨369, true, (43547/250000)⟩⟩, ⟨.polynomial 18, [50, 13, 9, 72, 53, 8, 46], ⟨168, true, (190201/1000000)⟩⟩]
def state29 : List Endpoint := [⟨168, true, (190201/1000000)⟩, ⟨369, true, (43547/250000)⟩, ⟨136, true, (283961/1000000)⟩, ⟨178, true, (78879/500000)⟩, ⟨17, true, (170899/1000000)⟩, ⟨359, true, (41393/200000)⟩, ⟨56, true, (287951/1000000)⟩, ⟨456, true, (107549/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 50, [52, 14, 36, 62, 33, 61, 41], ⟨67, true, (30857/125000)⟩⟩, ⟨.polynomial 21, [53, 70, 68, 63, 33, 62, 42], ⟨267, true, (49069/200000)⟩⟩, ⟨.polynomial 51, [54, 13, 58, 64, 24, 63, 43], ⟨567, true, (2489/20000)⟩⟩, ⟨.polynomial 22, [81, 38, 74, 71, 41, 66, 50], ⟨257, true, (15281/125000)⟩⟩, ⟨.polynomial 52, [79, 59, 68, 8, 78, 62, 30], ⟨137, true, (194303/1000000)⟩⟩, ⟨.polynomial 53, [80, 57, 76, 6, 24, 27, 29], ⟨357, true, (185353/1000000)⟩⟩, ⟨.polynomial 54, [85, 59, 20, 73, 83, 41, 51], ⟨79, true, (100371/1000000)⟩⟩, ⟨.polynomial 60, [21, 59, 69, 0, 80, 60, 47], ⟨479, true, (33851/250000)⟩⟩]
def state30 : List Endpoint := [⟨479, true, (33851/250000)⟩, ⟨79, true, (100371/1000000)⟩, ⟨357, true, (185353/1000000)⟩, ⟨137, true, (194303/1000000)⟩, ⟨257, true, (15281/125000)⟩, ⟨567, true, (2489/20000)⟩, ⟨267, true, (49069/200000)⟩, ⟨67, true, (30857/125000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 55, [81, 14, 15], ⟨45, true, (977/2000)⟩⟩, ⟨.polynomial 27, [80, 13, 67], ⟨15, true, (356899/1000000)⟩⟩, ⟨.polynomial 56, [81, 3, 66], ⟨59, true, (286371/1000000)⟩⟩, ⟨.polynomial 28, [10, 4, 63], ⟨69, true, (440227/1000000)⟩⟩, ⟨.polynomial 29, [56, 79, 4], ⟨247, false, (159807/250000)⟩⟩, ⟨.polynomial 30, [9, 80, 69], ⟨259, true, (38531/125000)⟩⟩, ⟨.polynomial 31, [12, 81, 66], ⟨269, true, (86269/200000)⟩⟩, ⟨.polynomial 32, [23, 79, 22], ⟨345, true, (151363/500000)⟩⟩]
def state31 : List Endpoint := [⟨345, true, (151363/500000)⟩, ⟨269, true, (86269/200000)⟩, ⟨259, true, (38531/125000)⟩, ⟨247, false, (159807/250000)⟩, ⟨69, true, (440227/1000000)⟩, ⟨59, true, (286371/1000000)⟩, ⟨15, true, (356899/1000000)⟩, ⟨45, true, (977/2000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 57, [24, 39, 76], ⟨347, true, (85577/250000)⟩⟩, ⟨.polynomial 34, [79, 76, 17], ⟨148, true, (376201/1000000)⟩⟩, ⟨.polynomial 36, [76, 15, 73], ⟨156, true, (6209/20000)⟩⟩, ⟨.polynomial 37, [22, 72, 69], ⟨189, true, (171879/500000)⟩⟩, ⟨.polynomial 38, [10], ⟨13, true, (356899/1000000)⟩⟩, ⟨.polynomial 39, [32], ⟨134, false, (130193/200000)⟩⟩, ⟨.polynomial 40, [6], ⟨135, false, (348637/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 4,5, false⟩, [71, 85, 44, 96, 14, 34], ⟨456, true, (107829/1000000)⟩⟩]
def state32 : List Endpoint := [⟨456, true, (107829/1000000)⟩, ⟨135, false, (348637/500000)⟩, ⟨134, false, (130193/200000)⟩, ⟨13, true, (356899/1000000)⟩, ⟨189, true, (171879/500000)⟩, ⟨156, true, (6209/20000)⟩, ⟨148, true, (376201/1000000)⟩, ⟨347, true, (85577/250000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨456, true, (107829/1000000)⟩, ⟨135, false, (348637/500000)⟩, ⟨134, false, (130193/200000)⟩, ⟨13, true, (356899/1000000)⟩, ⟨189, true, (171879/500000)⟩, ⟨156, true, (6209/20000)⟩, ⟨148, true, (376201/1000000)⟩, ⟨347, true, (85577/250000)⟩, ⟨269, true, (86269/200000)⟩, ⟨259, true, (38531/125000)⟩, ⟨247, false, (159807/250000)⟩, ⟨69, true, (440227/1000000)⟩, ⟨59, true, (286371/1000000)⟩, ⟨15, true, (356899/1000000)⟩, ⟨479, true, (33851/250000)⟩, ⟨79, true, (100371/1000000)⟩, ⟨357, true, (185353/1000000)⟩, ⟨137, true, (194303/1000000)⟩, ⟨267, true, (49069/200000)⟩, ⟨67, true, (30857/125000)⟩, ⟨136, true, (283961/1000000)⟩, ⟨17, true, (170899/1000000)⟩, ⟨56, true, (287951/1000000)⟩, ⟨145, true, (69807/200000)⟩, ⟨14, true, (587533/1000000)⟩, ⟨457, true, (32607/200000)⟩, ⟨47, false, (144541/250000)⟩, ⟨27, true, (123967/1000000)⟩, ⟨169, false, (71557/200000)⟩, ⟨16, false, (134087/250000)⟩, ⟨149, false, (105782623461/250000000000)⟩, ⟨145, false, (128349583603/250000000000)⟩, ⟨345, false, (458339/1000000)⟩, ⟨249, false, (17352623191/20000000000)⟩, ⟨124, false, (207182603401/250000000000)⟩, ⟨15, false, (142433120401/250000000000)⟩, ⟨49, false, (825016353523/1000000000000)⟩, ⟨14, false, (180587/250000)⟩, ⟨45, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (541661/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (74015916819/125000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (234565087563/1000000000000)⟩, ⟨35, true, (541661/1000000)⟩, ⟨34, true, (293104303287/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (36889894449/200000000000)⟩, ⟨24, true, (86252728991/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 22, 23, 26, 28, 30, 35, 38, 40, 44, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(0,4,7), 6, 0,5, false⟩, [26, 49, 19, 62, 38, 60], ⟨56, false, (453063/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 3,4, false⟩, [27, 50, 20, 63, 66, 8], ⟨346, true, (1597/15625)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 4,9, false⟩, [28, 51, 21, 64, 63, 16], ⟨469, true, (33353/250000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 0,9, false⟩, [39, 0, 14, 65, 39], ⟨69, false, (119721/200000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,4, false⟩, [40, 1, 15, 66, 72, 61], ⟨246, true, (53063/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,6, false⟩, [40, 52, 26, 65, 68, 58, 25], ⟨367, true, (147279/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [16, 55, 24, 1, 15, 58, 51], ⟨569, true, (24863/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [39, 7, 60, 5, 10, 31, 20], ⟨16, true, (25231/62500)⟩⟩]
def state33 : List Endpoint := [⟨16, true, (25231/62500)⟩, ⟨569, true, (24863/200000)⟩, ⟨367, true, (147279/1000000)⟩, ⟨246, true, (53063/500000)⟩, ⟨69, false, (119721/200000)⟩, ⟨469, true, (33353/250000)⟩, ⟨346, true, (1597/15625)⟩, ⟨56, false, (453063/1000000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,4, true⟩, [9, 55, 25, 24, 73, 46, 45], ⟨47, false, (577897/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [40, 56, 59, 34, 74, 73, 12], ⟨37, true, (89597/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [41, 57, 60, 35, 34, 23], ⟨17, true, (171079/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 1,8, false⟩, [41, 53, 25, 61, 17, 15], ⟨178, true, (989/6250)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [40, 53, 54, 56, 35, 12, 64], ⟨457, true, (81703/500000)⟩⟩, ⟨.polynomial 58, [75, 35, 13], ⟨45, true, (24439/50000)⟩⟩, ⟨.polynomial 0, [76, 6, 65], ⟨14, true, (9214/15625)⟩⟩, ⟨.polynomial 3, [75, 4, 62], ⟨15, true, (357079/1000000)⟩⟩]
def state34 : List Endpoint := [⟨15, true, (357079/1000000)⟩, ⟨14, true, (9214/15625)⟩, ⟨45, true, (24439/50000)⟩, ⟨457, true, (81703/500000)⟩, ⟨178, true, (989/6250)⟩, ⟨17, true, (171079/1000000)⟩, ⟨37, true, (89597/250000)⟩, ⟨47, false, (577897/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 41, [14, 10, 65], ⟨347, true, (342487/1000000)⟩⟩, ⟨.polynomial 4, [4, 67, 64], ⟨145, true, (174703/500000)⟩⟩, ⟨.polynomial 42, [6, 60, 57], ⟨189, true, (4303/12500)⟩⟩, ⟨.polynomial 59, [84, 25, 4, 74, 21], ⟨48, true, (50727/200000)⟩⟩, ⟨.polynomial 43, [85, 69, 82, 3, 11], ⟨346, true, (25571/250000)⟩⟩, ⟨.polynomial 8, [7, 72, 83, 3, 58], ⟨456, true, (107913/1000000)⟩⟩, ⟨.polynomial 46, [86, 27, 6, 75, 23], ⟨56, true, (288791/1000000)⟩⟩, ⟨.polynomial 47, [87, 16, 35, 76, 22], ⟨359, true, (12963/62500)⟩⟩]
def state35 : List Endpoint := [⟨359, true, (12963/62500)⟩, ⟨56, true, (288791/1000000)⟩, ⟨456, true, (107913/1000000)⟩, ⟨346, true, (25571/250000)⟩, ⟨48, true, (50727/200000)⟩, ⟨189, true, (4303/12500)⟩, ⟨145, true, (174703/500000)⟩, ⟨347, true, (342487/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 11, [9, 71, 8, 74, 55], ⟨17, true, (10719/62500)⟩⟩, ⟨.polynomial 48, [75, 6, 31, 67, 55], ⟨178, true, (31669/200000)⟩⟩, ⟨.polynomial 17, [80, 88, 31, 91, 79, 11, 64], ⟨136, true, (142181/500000)⟩⟩, ⟨.polynomial 49, [80, 88, 20, 92, 3, 89, 65], ⟨369, true, (174301/1000000)⟩⟩, ⟨.polynomial 18, [68, 13, 9, 90, 71, 8, 64], ⟨168, true, (191051/1000000)⟩⟩, ⟨.polynomial 50, [70, 14, 44, 80, 40, 79, 59], ⟨67, true, (248427/1000000)⟩⟩, ⟨.polynomial 21, [71, 88, 86, 81, 38, 80, 60], ⟨267, true, (245389/1000000)⟩⟩, ⟨.polynomial 51, [72, 13, 76, 82, 24, 81, 61], ⟨567, true, (124559/1000000)⟩⟩]
def state36 : List Endpoint := [⟨567, true, (124559/1000000)⟩, ⟨267, true, (245389/1000000)⟩, ⟨67, true, (248427/1000000)⟩, ⟨168, true, (191051/1000000)⟩, ⟨369, true, (174301/1000000)⟩, ⟨136, true, (142181/500000)⟩, ⟨178, true, (31669/200000)⟩, ⟨17, true, (10719/62500)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨567, true, (124559/1000000)⟩, ⟨267, true, (245389/1000000)⟩, ⟨67, true, (248427/1000000)⟩, ⟨168, true, (191051/1000000)⟩, ⟨369, true, (174301/1000000)⟩, ⟨136, true, (142181/500000)⟩, ⟨178, true, (31669/200000)⟩, ⟨17, true, (10719/62500)⟩, ⟨56, true, (288791/1000000)⟩, ⟨456, true, (107913/1000000)⟩, ⟨346, true, (25571/250000)⟩, ⟨145, true, (174703/500000)⟩, ⟨14, true, (9214/15625)⟩, ⟨457, true, (81703/500000)⟩, ⟨37, true, (89597/250000)⟩, ⟨47, false, (577897/1000000)⟩, ⟨16, true, (25231/62500)⟩, ⟨569, true, (24863/200000)⟩, ⟨367, true, (147279/1000000)⟩, ⟨69, false, (119721/200000)⟩, ⟨56, false, (453063/1000000)⟩, ⟨479, true, (33851/250000)⟩, ⟨27, true, (123967/1000000)⟩, ⟨169, false, (71557/200000)⟩, ⟨16, false, (134087/250000)⟩, ⟨149, false, (105782623461/250000000000)⟩, ⟨145, false, (128349583603/250000000000)⟩, ⟨345, false, (458339/1000000)⟩, ⟨249, false, (17352623191/20000000000)⟩, ⟨124, false, (207182603401/250000000000)⟩, ⟨15, false, (142433120401/250000000000)⟩, ⟨49, false, (825016353523/1000000000000)⟩, ⟨14, false, (180587/250000)⟩, ⟨45, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (541661/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (74015916819/125000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (234565087563/1000000000000)⟩, ⟨35, true, (541661/1000000)⟩, ⟨34, true, (293104303287/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (36889894449/200000000000)⟩, ⟨24, true, (86252728991/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 14, 17, 19, 22, 23, 24, 25, 26, 28, 31, 46, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.polynomial 22, [62, 21, 55, 52, 22, 47, 31], ⟨257, true, (122477/1000000)⟩⟩, ⟨.polynomial 52, [60, 40, 49, 8, 59, 43, 21], ⟨137, true, (9727/50000)⟩⟩, ⟨.polynomial 53, [61, 38, 57, 6, 16, 19, 21], ⟨357, true, (9283/50000)⟩⟩, ⟨.polynomial 54, [66, 40, 15, 54, 64, 24, 32], ⟨79, true, (100729/1000000)⟩⟩, ⟨.polynomial 60, [16, 40, 50, 0, 61, 41, 28], ⟨479, true, (135841/1000000)⟩⟩, ⟨.polynomial 55, [62, 13, 14], ⟨45, true, (61213/125000)⟩⟩, ⟨.polynomial 27, [61, 13, 48], ⟨15, true, (5586/15625)⟩⟩, ⟨.polynomial 56, [62, 3, 47], ⟨59, true, (286729/1000000)⟩⟩]
def state37 : List Endpoint := [⟨59, true, (286729/1000000)⟩, ⟨15, true, (5586/15625)⟩, ⟨45, true, (61213/125000)⟩, ⟨479, true, (135841/1000000)⟩, ⟨79, true, (100729/1000000)⟩, ⟨357, true, (9283/50000)⟩, ⟨137, true, (9727/50000)⟩, ⟨257, true, (122477/1000000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 28, [10, 4, 44], ⟨69, true, (110539/250000)⟩⟩, ⟨.polynomial 29, [37, 60, 4], ⟨247, false, (638791/1000000)⟩⟩, ⟨.polynomial 30, [9, 61, 50], ⟨259, true, (308477/1000000)⟩⟩, ⟨.polynomial 31, [12, 62, 47], ⟨269, true, (431389/1000000)⟩⟩, ⟨.polynomial 32, [22, 60, 21], ⟨345, true, (303197/1000000)⟩⟩, ⟨.polynomial 57, [23, 31, 57], ⟨347, true, (342563/1000000)⟩⟩, ⟨.polynomial 34, [60, 57, 17], ⟨148, true, (377051/1000000)⟩⟩, ⟨.polynomial 36, [57, 15, 54], ⟨156, true, (310559/1000000)⟩⟩]
def state38 : List Endpoint := [⟨156, true, (310559/1000000)⟩, ⟨148, true, (377051/1000000)⟩, ⟨347, true, (342563/1000000)⟩, ⟨345, true, (303197/1000000)⟩, ⟨269, true, (431389/1000000)⟩, ⟨259, true, (308477/1000000)⟩, ⟨247, false, (638791/1000000)⟩, ⟨69, true, (110539/250000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 37, [22, 53, 50], ⟨189, true, (68869/200000)⟩⟩, ⟨.polynomial 38, [10], ⟨13, true, (5586/15625)⟩⟩, ⟨.polynomial 39, [29], ⟨134, false, (325297/500000)⟩⟩, ⟨.polynomial 40, [6], ⟨135, false, (696803/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 4,5, false⟩, [52, 66, 36, 77, 14, 31], ⟨456, true, (1688/15625)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 0,5, false⟩, [36, 65, 23, 78, 54, 76], ⟨56, false, (452953/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 3,4, false⟩, [37, 66, 24, 79, 82, 8], ⟨346, true, (12787/125000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 4,9, false⟩, [38, 67, 25, 80, 79, 18], ⟨469, true, (16693/125000)⟩⟩]
def state39 : List Endpoint := [⟨469, true, (16693/125000)⟩, ⟨346, true, (12787/125000)⟩, ⟨56, false, (452953/1000000)⟩, ⟨456, true, (1688/15625)⟩, ⟨135, false, (696803/1000000)⟩, ⟨134, false, (325297/500000)⟩, ⟨13, true, (5586/15625)⟩, ⟨189, true, (68869/200000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(0,4,9), 6, 0,9, false⟩, [55, 0, 15, 81, 55], ⟨69, false, (598473/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,4, false⟩, [56, 1, 16, 82, 88, 77], ⟨246, true, (53077/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,6, false⟩, [56, 68, 33, 81, 84, 74, 31], ⟨367, true, (29469/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [17, 71, 28, 1, 16, 74, 67], ⟨569, true, (12437/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [55, 7, 76, 5, 10, 40, 21], ⟨16, true, (404617/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,4, true⟩, [9, 71, 27, 26, 89, 62, 61], ⟨47, false, (144447/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [56, 72, 75, 43, 90, 89, 12], ⟨37, true, (179313/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [57, 73, 76, 44, 43, 24], ⟨17, true, (171581/1000000)⟩⟩]
def state40 : List Endpoint := [⟨17, true, (171581/1000000)⟩, ⟨37, true, (179313/500000)⟩, ⟨47, false, (144447/250000)⟩, ⟨16, true, (404617/1000000)⟩, ⟨569, true, (12437/100000)⟩, ⟨367, true, (29469/200000)⟩, ⟨246, true, (53077/500000)⟩, ⟨69, false, (598473/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨17, true, (171581/1000000)⟩, ⟨37, true, (179313/500000)⟩, ⟨47, false, (144447/250000)⟩, ⟨16, true, (404617/1000000)⟩, ⟨569, true, (12437/100000)⟩, ⟨367, true, (29469/200000)⟩, ⟨69, false, (598473/1000000)⟩, ⟨346, true, (12787/125000)⟩, ⟨56, false, (452953/1000000)⟩, ⟨456, true, (1688/15625)⟩, ⟨135, false, (696803/1000000)⟩, ⟨134, false, (325297/500000)⟩, ⟨189, true, (68869/200000)⟩, ⟨156, true, (310559/1000000)⟩, ⟨148, true, (377051/1000000)⟩, ⟨269, true, (431389/1000000)⟩, ⟨69, true, (110539/250000)⟩, ⟨59, true, (286729/1000000)⟩, ⟨479, true, (135841/1000000)⟩, ⟨79, true, (100729/1000000)⟩, ⟨56, true, (288791/1000000)⟩, ⟨145, true, (174703/500000)⟩, ⟨27, true, (123967/1000000)⟩, ⟨169, false, (71557/200000)⟩, ⟨16, false, (134087/250000)⟩, ⟨149, false, (105782623461/250000000000)⟩, ⟨145, false, (128349583603/250000000000)⟩, ⟨345, false, (458339/1000000)⟩, ⟨249, false, (17352623191/20000000000)⟩, ⟨124, false, (207182603401/250000000000)⟩, ⟨15, false, (142433120401/250000000000)⟩, ⟨49, false, (825016353523/1000000000000)⟩, ⟨14, false, (180587/250000)⟩, ⟨45, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (541661/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (74015916819/125000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (234565087563/1000000000000)⟩, ⟨35, true, (541661/1000000)⟩, ⟨34, true, (293104303287/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (36889894449/200000000000)⟩, ⟨24, true, (86252728991/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 7, 9, 10, 11, 12, 13, 15, 16, 17, 20, 23, 24, 27, 28, 40, 43, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 1,8, false⟩, [25, 37, 18, 45, 14, 12], ⟨178, true, (31711/200000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [24, 37, 38, 40, 22, 10, 48], ⟨457, true, (32711/200000)⟩⟩, ⟨.polynomial 58, [59, 22, 11], ⟨45, true, (489823/1000000)⟩⟩, ⟨.polynomial 0, [60, 6, 49], ⟨14, true, (590617/1000000)⟩⟩, ⟨.polynomial 3, [59, 4, 46], ⟨15, true, (357581/1000000)⟩⟩, ⟨.polynomial 41, [12, 10, 49], ⟨347, true, (342641/1000000)⟩⟩, ⟨.polynomial 4, [4, 51, 48], ⟨145, true, (69911/200000)⟩⟩, ⟨.polynomial 42, [6, 44, 41], ⟨189, true, (68911/200000)⟩⟩]
def state41 : List Endpoint := [⟨189, true, (68911/200000)⟩, ⟨145, true, (69911/200000)⟩, ⟨347, true, (342641/1000000)⟩, ⟨15, true, (357581/1000000)⟩, ⟨14, true, (590617/1000000)⟩, ⟨45, true, (489823/1000000)⟩, ⟨457, true, (32711/200000)⟩, ⟨178, true, (31711/200000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 59, [68, 22, 4, 58, 19], ⟨48, true, (127147/500000)⟩⟩, ⟨.polynomial 43, [69, 53, 66, 3, 11], ⟨346, true, (12791/125000)⟩⟩, ⟨.polynomial 8, [7, 56, 67, 3, 42], ⟨456, true, (108067/1000000)⟩⟩, ⟨.polynomial 46, [70, 24, 6, 59, 21], ⟨56, true, (144569/500000)⟩⟩, ⟨.polynomial 47, [71, 16, 29, 60, 20], ⟨359, true, (103799/500000)⟩⟩, ⟨.polynomial 11, [9, 55, 8, 58, 39], ⟨17, true, (85881/500000)⟩⟩, ⟨.polynomial 48, [59, 6, 28, 51, 39], ⟨178, true, (79301/500000)⟩⟩, ⟨.polynomial 17, [64, 72, 28, 75, 63, 11, 48], ⟨136, true, (284533/1000000)⟩⟩]
def state42 : List Endpoint := [⟨136, true, (284533/1000000)⟩, ⟨178, true, (79301/500000)⟩, ⟨17, true, (85881/500000)⟩, ⟨359, true, (103799/500000)⟩, ⟨56, true, (144569/500000)⟩, ⟨456, true, (108067/1000000)⟩, ⟨346, true, (12791/125000)⟩, ⟨48, true, (127147/500000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 49, [64, 72, 20, 76, 3, 73, 49], ⟨369, true, (3487/20000)⟩⟩, ⟨.polynomial 18, [52, 13, 9, 74, 55, 8, 48], ⟨168, true, (191413/1000000)⟩⟩, ⟨.polynomial 50, [54, 14, 37, 64, 34, 63, 43], ⟨67, true, (62283/250000)⟩⟩, ⟨.polynomial 21, [55, 72, 70, 65, 34, 64, 44], ⟨267, true, (245399/1000000)⟩⟩, ⟨.polynomial 51, [56, 13, 60, 66, 24, 65, 45], ⟨567, true, (31151/250000)⟩⟩, ⟨.polynomial 22, [83, 39, 76, 73, 43, 68, 52], ⟨257, true, (4903/40000)⟩⟩, ⟨.polynomial 52, [81, 61, 70, 8, 80, 64, 30], ⟨137, true, (2433/12500)⟩⟩, ⟨.polynomial 53, [82, 59, 78, 6, 24, 27, 29], ⟨357, true, (185791/1000000)⟩⟩]
def state43 : List Endpoint := [⟨357, true, (185791/1000000)⟩, ⟨137, true, (2433/12500)⟩, ⟨257, true, (4903/40000)⟩, ⟨567, true, (31151/250000)⟩, ⟨267, true, (245399/1000000)⟩, ⟨67, true, (62283/250000)⟩, ⟨168, true, (191413/1000000)⟩, ⟨369, true, (3487/20000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 54, [87, 61, 20, 75, 85, 42, 53], ⟨79, true, (100881/1000000)⟩⟩, ⟨.polynomial 60, [21, 61, 71, 0, 82, 62, 49], ⟨479, true, (136027/1000000)⟩⟩, ⟨.polynomial 55, [83, 14, 15], ⟨45, true, (98041/200000)⟩⟩, ⟨.polynomial 27, [82, 13, 69], ⟨15, true, (178881/500000)⟩⟩, ⟨.polynomial 56, [83, 3, 68], ⟨59, true, (286881/1000000)⟩⟩, ⟨.polynomial 28, [10, 4, 65], ⟨69, true, (443013/1000000)⟩⟩, ⟨.polynomial 29, [58, 81, 4], ⟨247, false, (127721/200000)⟩⟩, ⟨.polynomial 30, [9, 82, 71], ⟨259, true, (12343/40000)⟩⟩]
def state44 : List Endpoint := [⟨259, true, (12343/40000)⟩, ⟨247, false, (127721/200000)⟩, ⟨69, true, (443013/1000000)⟩, ⟨59, true, (286881/1000000)⟩, ⟨15, true, (178881/500000)⟩, ⟨45, true, (98041/200000)⟩, ⟨479, true, (136027/1000000)⟩, ⟨79, true, (100881/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 31, [12, 83, 68], ⟨269, true, (431399/1000000)⟩⟩, ⟨.polynomial 32, [23, 81, 22], ⟨345, true, (60679/200000)⟩⟩, ⟨.polynomial 57, [24, 39, 78], ⟨347, true, (342673/1000000)⟩⟩, ⟨.polynomial 34, [81, 78, 17], ⟨148, true, (377413/1000000)⟩⟩, ⟨.polynomial 36, [78, 15, 75], ⟨156, true, (77651/250000)⟩⟩, ⟨.polynomial 37, [22, 74, 71], ⟨189, true, (172301/500000)⟩⟩, ⟨.polynomial 38, [10], ⟨13, true, (178881/500000)⟩⟩, ⟨.polynomial 39, [32], ⟨134, false, (130089/200000)⟩⟩]
def state45 : List Endpoint := [⟨134, false, (130089/200000)⟩, ⟨13, true, (178881/500000)⟩, ⟨189, true, (172301/500000)⟩, ⟨156, true, (77651/250000)⟩, ⟨148, true, (377413/1000000)⟩, ⟨347, true, (342673/1000000)⟩, ⟨345, true, (60679/200000)⟩, ⟨269, true, (431399/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨134, false, (130089/200000)⟩, ⟨13, true, (178881/500000)⟩, ⟨189, true, (172301/500000)⟩, ⟨156, true, (77651/250000)⟩, ⟨148, true, (377413/1000000)⟩, ⟨347, true, (342673/1000000)⟩, ⟨345, true, (60679/200000)⟩, ⟨269, true, (431399/1000000)⟩, ⟨259, true, (12343/40000)⟩, ⟨247, false, (127721/200000)⟩, ⟨69, true, (443013/1000000)⟩, ⟨59, true, (286881/1000000)⟩, ⟨15, true, (178881/500000)⟩, ⟨45, true, (98041/200000)⟩, ⟨479, true, (136027/1000000)⟩, ⟨79, true, (100881/1000000)⟩, ⟨357, true, (185791/1000000)⟩, ⟨137, true, (2433/12500)⟩, ⟨267, true, (245399/1000000)⟩, ⟨67, true, (62283/250000)⟩, ⟨136, true, (284533/1000000)⟩, ⟨17, true, (85881/500000)⟩, ⟨56, true, (144569/500000)⟩, ⟨145, true, (69911/200000)⟩, ⟨14, true, (590617/1000000)⟩, ⟨457, true, (32711/200000)⟩, ⟨47, false, (144447/250000)⟩, ⟨16, true, (404617/1000000)⟩, ⟨27, true, (123967/1000000)⟩, ⟨169, false, (71557/200000)⟩, ⟨16, false, (134087/250000)⟩, ⟨149, false, (105782623461/250000000000)⟩, ⟨145, false, (128349583603/250000000000)⟩, ⟨345, false, (458339/1000000)⟩, ⟨249, false, (17352623191/20000000000)⟩, ⟨124, false, (207182603401/250000000000)⟩, ⟨15, false, (142433120401/250000000000)⟩, ⟨49, false, (825016353523/1000000000000)⟩, ⟨14, false, (180587/250000)⟩, ⟨45, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (541661/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (74015916819/125000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (234565087563/1000000000000)⟩, ⟨35, true, (541661/1000000)⟩, ⟨34, true, (293104303287/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (36889894449/200000000000)⟩, ⟨24, true, (86252728991/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 24, 26, 28, 33, 36, 38, 42, 43, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.polynomial 40, [6], ⟨135, false, (139321/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 4,5, false⟩, [39, 53, 28, 64, 14, 24], ⟨456, true, (27029/250000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 0,5, false⟩, [28, 52, 21, 65, 41, 63], ⟨56, false, (113227/250000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 3,4, false⟩, [29, 53, 22, 66, 69, 8], ⟨346, true, (102333/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 4,9, false⟩, [30, 54, 23, 67, 66, 18], ⟨469, true, (167/1250)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 0,9, false⟩, [42, 0, 15, 68, 42], ⟨69, false, (598417/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,4, false⟩, [43, 1, 16, 69, 75, 64], ⟨246, true, (53083/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,6, false⟩, [43, 55, 28, 68, 71, 61, 27], ⟨367, true, (147373/1000000)⟩⟩]
def state46 : List Endpoint := [⟨367, true, (147373/1000000)⟩, ⟨246, true, (53083/500000)⟩, ⟨69, false, (598417/1000000)⟩, ⟨469, true, (167/1250)⟩, ⟨346, true, (102333/1000000)⟩, ⟨56, false, (113227/250000)⟩, ⟨456, true, (27029/250000)⟩, ⟨135, false, (139321/200000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [17, 58, 26, 1, 16, 61, 54], ⟨569, true, (62197/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [42, 7, 63, 5, 10, 33, 21], ⟨16, true, (405009/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,4, true⟩, [9, 58, 27, 26, 76, 49, 48], ⟨47, false, (288871/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [43, 59, 62, 36, 77, 76, 12], ⟨37, true, (358727/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [44, 60, 63, 37, 36, 24], ⟨17, true, (85897/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 1,8, false⟩, [44, 56, 27, 64, 17, 15], ⟨178, true, (158691/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [43, 56, 57, 59, 37, 12, 67], ⟨457, true, (5113/31250)⟩⟩, ⟨.polynomial 58, [78, 37, 13], ⟨45, true, (245127/500000)⟩⟩]
def state47 : List Endpoint := [⟨45, true, (245127/500000)⟩, ⟨457, true, (5113/31250)⟩, ⟨178, true, (158691/1000000)⟩, ⟨17, true, (85897/500000)⟩, ⟨37, true, (358727/1000000)⟩, ⟨47, false, (288871/500000)⟩, ⟨16, true, (405009/1000000)⟩, ⟨569, true, (62197/500000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 0, [79, 6, 68], ⟨14, true, (591009/1000000)⟩⟩, ⟨.polynomial 3, [78, 4, 65], ⟨15, true, (178897/500000)⟩⟩, ⟨.polynomial 41, [14, 10, 68], ⟨347, true, (171353/500000)⟩⟩, ⟨.polynomial 4, [4, 70, 67], ⟨145, true, (21851/62500)⟩⟩, ⟨.polynomial 42, [6, 63, 60], ⟨189, true, (344691/1000000)⟩⟩, ⟨.polynomial 59, [87, 25, 4, 77, 21], ⟨48, true, (63643/250000)⟩⟩, ⟨.polynomial 43, [88, 72, 85, 3, 11], ⟨346, true, (102347/1000000)⟩⟩, ⟨.polynomial 8, [7, 75, 86, 3, 61], ⟨456, true, (10813/100000)⟩⟩]
def state48 : List Endpoint := [⟨456, true, (10813/100000)⟩, ⟨346, true, (102347/1000000)⟩, ⟨48, true, (63643/250000)⟩, ⟨189, true, (344691/1000000)⟩, ⟨145, true, (21851/62500)⟩, ⟨347, true, (171353/500000)⟩, ⟨15, true, (178897/500000)⟩, ⟨14, true, (591009/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 46, [89, 27, 6, 78, 23], ⟨56, true, (72321/250000)⟩⟩, ⟨.polynomial 47, [90, 16, 36, 79, 22], ⟨359, true, (103839/500000)⟩⟩, ⟨.polynomial 11, [9, 74, 8, 77, 58], ⟨17, true, (171871/1000000)⟩⟩, ⟨.polynomial 48, [78, 6, 31, 70, 58], ⟨178, true, (158711/1000000)⟩⟩, ⟨.polynomial 17, [83, 91, 31, 94, 82, 11, 67], ⟨136, true, (56921/200000)⟩⟩, ⟨.polynomial 49, [83, 91, 20, 95, 3, 92, 68], ⟨369, true, (174371/1000000)⟩⟩, ⟨.polynomial 18, [71, 13, 9, 93, 74, 8, 67], ⟨168, true, (95783/500000)⟩⟩, ⟨.polynomial 50, [73, 14, 46, 83, 41, 82, 62], ⟨67, true, (1559/6250)⟩⟩]
def state49 : List Endpoint := [⟨67, true, (1559/6250)⟩, ⟨168, true, (95783/500000)⟩, ⟨369, true, (174371/1000000)⟩, ⟨136, true, (56921/200000)⟩, ⟨178, true, (158711/1000000)⟩, ⟨17, true, (171871/1000000)⟩, ⟨359, true, (103839/500000)⟩, ⟨56, true, (72321/250000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨67, true, (1559/6250)⟩, ⟨168, true, (95783/500000)⟩, ⟨369, true, (174371/1000000)⟩, ⟨136, true, (56921/200000)⟩, ⟨178, true, (158711/1000000)⟩, ⟨17, true, (171871/1000000)⟩, ⟨56, true, (72321/250000)⟩, ⟨456, true, (10813/100000)⟩, ⟨346, true, (102347/1000000)⟩, ⟨145, true, (21851/62500)⟩, ⟨14, true, (591009/1000000)⟩, ⟨457, true, (5113/31250)⟩, ⟨37, true, (358727/1000000)⟩, ⟨47, false, (288871/500000)⟩, ⟨16, true, (405009/1000000)⟩, ⟨569, true, (62197/500000)⟩, ⟨367, true, (147373/1000000)⟩, ⟨69, false, (598417/1000000)⟩, ⟨56, false, (113227/250000)⟩, ⟨269, true, (431399/1000000)⟩, ⟨479, true, (136027/1000000)⟩, ⟨27, true, (123967/1000000)⟩, ⟨169, false, (71557/200000)⟩, ⟨16, false, (134087/250000)⟩, ⟨149, false, (105782623461/250000000000)⟩, ⟨145, false, (128349583603/250000000000)⟩, ⟨345, false, (458339/1000000)⟩, ⟨249, false, (17352623191/20000000000)⟩, ⟨124, false, (207182603401/250000000000)⟩, ⟨15, false, (142433120401/250000000000)⟩, ⟨49, false, (825016353523/1000000000000)⟩, ⟨14, false, (180587/250000)⟩, ⟨45, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (541661/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (74015916819/125000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (234565087563/1000000000000)⟩, ⟨35, true, (541661/1000000)⟩, ⟨34, true, (293104303287/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (36889894449/200000000000)⟩, ⟨24, true, (86252728991/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 7, 8, 9, 12, 15, 17, 20, 21, 22, 23, 24, 26, 29, 39, 46, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.polynomial 21, [35, 52, 50, 45, 19, 44, 24], ⟨267, true, (245401/1000000)⟩⟩, ⟨.polynomial 51, [36, 10, 40, 46, 16, 45, 25], ⟨567, true, (124623/1000000)⟩⟩, ⟨.polynomial 22, [63, 22, 56, 53, 23, 48, 32], ⟨257, true, (122617/1000000)⟩⟩, ⟨.polynomial 52, [61, 41, 50, 8, 60, 44, 21], ⟨137, true, (194681/1000000)⟩⟩, ⟨.polynomial 53, [62, 39, 58, 6, 16, 19, 21], ⟨357, true, (185847/1000000)⟩⟩, ⟨.polynomial 54, [67, 41, 15, 55, 65, 25, 33], ⟨79, true, (50473/500000)⟩⟩, ⟨.polynomial 60, [16, 41, 51, 0, 62, 42, 29], ⟨479, true, (136107/1000000)⟩⟩, ⟨.polynomial 55, [63, 13, 14], ⟨45, true, (245207/500000)⟩⟩]
def state50 : List Endpoint := [⟨45, true, (245207/500000)⟩, ⟨479, true, (136107/1000000)⟩, ⟨79, true, (50473/500000)⟩, ⟨357, true, (185847/1000000)⟩, ⟨137, true, (194681/1000000)⟩, ⟨257, true, (122617/1000000)⟩, ⟨567, true, (124623/1000000)⟩, ⟨267, true, (245401/1000000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 27, [62, 13, 49], ⟨15, true, (357871/1000000)⟩⟩, ⟨.polynomial 56, [63, 3, 48], ⟨59, true, (143473/500000)⟩⟩, ⟨.polynomial 28, [10, 4, 45], ⟨69, true, (221693/500000)⟩⟩, ⟨.polynomial 29, [38, 61, 4], ⟨247, false, (25541/40000)⟩⟩, ⟨.polynomial 30, [9, 62, 51], ⟨259, true, (308617/1000000)⟩⟩, ⟨.polynomial 32, [21, 60, 20], ⟨345, true, (303477/1000000)⟩⟩, ⟨.polynomial 57, [22, 30, 57], ⟨347, true, (1071/3125)⟩⟩, ⟨.polynomial 34, [60, 57, 16], ⟨148, true, (188783/500000)⟩⟩]
def state51 : List Endpoint := [⟨148, true, (188783/500000)⟩, ⟨347, true, (1071/3125)⟩, ⟨345, true, (303477/1000000)⟩, ⟨259, true, (308617/1000000)⟩, ⟨247, false, (25541/40000)⟩, ⟨69, true, (221693/500000)⟩, ⟨59, true, (143473/500000)⟩, ⟨15, true, (357871/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 36, [57, 14, 54], ⟨156, true, (310623/1000000)⟩⟩, ⟨.polynomial 37, [21, 53, 50], ⟨189, true, (344711/1000000)⟩⟩, ⟨.polynomial 38, [9], ⟨13, true, (357871/1000000)⟩⟩, ⟨.polynomial 39, [28], ⟨134, false, (40649/62500)⟩⟩, ⟨.polynomial 40, [6], ⟨135, false, (696523/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 4,5, false⟩, [52, 66, 35, 77, 13, 30], ⟨456, true, (108151/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 0,5, false⟩, [35, 65, 22, 78, 54, 76], ⟨56, false, (452889/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 3,4, false⟩, [36, 66, 23, 79, 82, 8], ⟨346, true, (102349/1000000)⟩⟩]
def state52 : List Endpoint := [⟨346, true, (102349/1000000)⟩, ⟨56, false, (452889/1000000)⟩, ⟨456, true, (108151/1000000)⟩, ⟨135, false, (696523/1000000)⟩, ⟨134, false, (40649/62500)⟩, ⟨13, true, (357871/1000000)⟩, ⟨189, true, (344711/1000000)⟩, ⟨156, true, (310623/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(0,4,7), 6, 4,9, false⟩, [37, 67, 24, 80, 79, 17], ⟨469, true, (133623/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 0,9, false⟩, [55, 0, 14, 81, 55], ⟨69, false, (299197/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,4, false⟩, [56, 1, 15, 82, 88, 77], ⟨246, true, (10617/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,6, false⟩, [56, 68, 32, 81, 84, 74, 30], ⟨367, true, (18423/125000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [16, 71, 27, 1, 15, 74, 67], ⟨569, true, (31101/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [55, 7, 76, 5, 10, 39, 20], ⟨16, true, (50647/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,4, true⟩, [9, 71, 26, 25, 89, 62, 61], ⟨47, false, (144431/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [56, 72, 75, 42, 90, 89, 12], ⟨37, true, (358769/1000000)⟩⟩]
def state53 : List Endpoint := [⟨37, true, (358769/1000000)⟩, ⟨47, false, (144431/250000)⟩, ⟨16, true, (50647/125000)⟩, ⟨569, true, (31101/250000)⟩, ⟨367, true, (18423/125000)⟩, ⟨246, true, (10617/100000)⟩, ⟨69, false, (299197/500000)⟩, ⟨469, true, (133623/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨37, true, (358769/1000000)⟩, ⟨47, false, (144431/250000)⟩, ⟨16, true, (50647/125000)⟩, ⟨569, true, (31101/250000)⟩, ⟨367, true, (18423/125000)⟩, ⟨69, false, (299197/500000)⟩, ⟨346, true, (102349/1000000)⟩, ⟨56, false, (452889/1000000)⟩, ⟨456, true, (108151/1000000)⟩, ⟨135, false, (696523/1000000)⟩, ⟨134, false, (40649/62500)⟩, ⟨189, true, (344711/1000000)⟩, ⟨156, true, (310623/1000000)⟩, ⟨148, true, (188783/500000)⟩, ⟨69, true, (221693/500000)⟩, ⟨59, true, (143473/500000)⟩, ⟨15, true, (357871/1000000)⟩, ⟨479, true, (136107/1000000)⟩, ⟨79, true, (50473/500000)⟩, ⟨56, true, (72321/250000)⟩, ⟨145, true, (21851/62500)⟩, ⟨14, true, (591009/1000000)⟩, ⟨457, true, (5113/31250)⟩, ⟨169, false, (71557/200000)⟩, ⟨16, false, (134087/250000)⟩, ⟨149, false, (105782623461/250000000000)⟩, ⟨145, false, (128349583603/250000000000)⟩, ⟨345, false, (458339/1000000)⟩, ⟨124, false, (207182603401/250000000000)⟩, ⟨15, false, (142433120401/250000000000)⟩, ⟨49, false, (825016353523/1000000000000)⟩, ⟨14, false, (180587/250000)⟩, ⟨45, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (541661/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (234565087563/1000000000000)⟩, ⟨35, true, (541661/1000000)⟩, ⟨34, true, (293104303287/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (86252728991/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 6, 8, 9, 10, 11, 12, 14, 15, 16, 21, 22, 23, 25, 26, 38, 41, 42, 43, 54, 55, 56, 57, 58, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [26, 41, 44, 22, 21, 16], ⟨17, true, (34377/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 1,8, false⟩, [26, 37, 18, 45, 14, 12], ⟨178, true, (158749/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [25, 37, 38, 40, 22, 10, 48], ⟨457, true, (163641/1000000)⟩⟩, ⟨.polynomial 58, [57, 22, 11], ⟨45, true, (98087/200000)⟩⟩, ⟨.polynomial 0, [58, 6, 49], ⟨14, true, (73897/125000)⟩⟩, ⟨.polynomial 3, [57, 4, 46], ⟨15, true, (71577/200000)⟩⟩, ⟨.polynomial 41, [12, 10, 49], ⟨347, true, (342733/1000000)⟩⟩, ⟨.polynomial 4, [4, 51, 48], ⟨145, true, (349641/1000000)⟩⟩]
def state54 : List Endpoint := [⟨145, true, (349641/1000000)⟩, ⟨347, true, (342733/1000000)⟩, ⟨15, true, (71577/200000)⟩, ⟨14, true, (73897/125000)⟩, ⟨45, true, (98087/200000)⟩, ⟨457, true, (163641/1000000)⟩, ⟨178, true, (158749/1000000)⟩, ⟨17, true, (34377/200000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 42, [6, 44, 41], ⟨189, true, (344749/1000000)⟩⟩, ⟨.polynomial 59, [66, 22, 4, 58, 19], ⟨48, true, (7959/31250)⟩⟩, ⟨.polynomial 43, [67, 53, 64, 3, 11], ⟨346, true, (51177/500000)⟩⟩, ⟨.polynomial 8, [7, 56, 65, 3, 42], ⟨456, true, (108157/1000000)⟩⟩, ⟨.polynomial 46, [68, 24, 6, 59, 21], ⟨56, true, (57869/200000)⟩⟩, ⟨.polynomial 47, [69, 16, 28, 60, 20], ⟨359, true, (6491/31250)⟩⟩, ⟨.polynomial 11, [9, 55, 8, 58, 40], ⟨17, true, (85959/500000)⟩⟩, ⟨.polynomial 48, [59, 6, 28, 51, 40], ⟨178, true, (158757/1000000)⟩⟩]
def state55 : List Endpoint := [⟨178, true, (158757/1000000)⟩, ⟨17, true, (85959/500000)⟩, ⟨359, true, (6491/31250)⟩, ⟨56, true, (57869/200000)⟩, ⟨456, true, (108157/1000000)⟩, ⟨346, true, (51177/500000)⟩, ⟨48, true, (7959/31250)⟩, ⟨189, true, (344749/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 17, [64, 70, 28, 73, 63, 11, 48], ⟨136, true, (56927/200000)⟩⟩, ⟨.polynomial 49, [64, 70, 20, 74, 3, 71, 49], ⟨369, true, (8719/50000)⟩⟩, ⟨.polynomial 18, [52, 13, 9, 72, 55, 8, 48], ⟨168, true, (191631/1000000)⟩⟩, ⟨.polynomial 50, [54, 14, 37, 64, 33, 63, 44], ⟨67, true, (249573/1000000)⟩⟩, ⟨.polynomial 52, [76, 58, 67, 5, 75, 61, 27], ⟨137, true, (194699/1000000)⟩⟩, ⟨.polynomial 53, [77, 56, 73, 3, 21, 24, 26], ⟨357, true, (185871/1000000)⟩⟩, ⟨.polynomial 54, [81, 58, 17, 72, 80, 39, 50], ⟨79, true, (50487/500000)⟩⟩, ⟨.polynomial 60, [18, 58, 68, 0, 77, 59, 47], ⟨479, true, (6807/50000)⟩⟩]
def state56 : List Endpoint := [⟨479, true, (6807/50000)⟩, ⟨79, true, (50487/500000)⟩, ⟨357, true, (185871/1000000)⟩, ⟨137, true, (194699/1000000)⟩, ⟨67, true, (249573/1000000)⟩, ⟨168, true, (191631/1000000)⟩, ⟨369, true, (8719/50000)⟩, ⟨136, true, (56927/200000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def kept57 : List Endpoint := [⟨479, true, (6807/50000)⟩, ⟨357, true, (185871/1000000)⟩, ⟨137, true, (194699/1000000)⟩, ⟨67, true, (249573/1000000)⟩, ⟨168, true, (191631/1000000)⟩, ⟨136, true, (56927/200000)⟩, ⟨178, true, (158757/1000000)⟩, ⟨17, true, (85959/500000)⟩, ⟨56, true, (57869/200000)⟩, ⟨456, true, (108157/1000000)⟩, ⟨346, true, (51177/500000)⟩, ⟨145, true, (349641/1000000)⟩, ⟨14, true, (73897/125000)⟩, ⟨457, true, (163641/1000000)⟩, ⟨47, false, (144431/250000)⟩, ⟨16, true, (50647/125000)⟩, ⟨367, true, (18423/125000)⟩, ⟨169, false, (71557/200000)⟩, ⟨16, false, (134087/250000)⟩, ⟨149, false, (105782623461/250000000000)⟩, ⟨145, false, (128349583603/250000000000)⟩, ⟨345, false, (458339/1000000)⟩, ⟨124, false, (207182603401/250000000000)⟩, ⟨15, false, (142433120401/250000000000)⟩, ⟨49, false, (825016353523/1000000000000)⟩, ⟨14, false, (180587/250000)⟩, ⟨45, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (234565087563/1000000000000)⟩, ⟨34, true, (293104303287/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (86252728991/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked57 : references state56 [0, 2, 3, 4, 5, 7, 8, 9, 11, 12, 13, 16, 19, 21, 25, 26, 28, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 78, 79, 81, 82, 83, 84] = some kept57 := by decide +kernel

def steps57 : List Step := [⟨.polynomial 55, [46, 8, 9], ⟨45, true, (245251/500000)⟩⟩, ⟨.polynomial 27, [46, 8, 36], ⟨15, true, (178959/500000)⟩⟩, ⟨.polynomial 32, [12, 43, 11], ⟨345, true, (303511/1000000)⟩⟩, ⟨.polynomial 57, [13, 19, 40], ⟨347, true, (171369/500000)⟩⟩, ⟨.polynomial 34, [43, 40, 8], ⟨148, true, (377631/1000000)⟩⟩, ⟨.polynomial 37, [11, 35, 32], ⟨189, true, (344757/1000000)⟩⟩, ⟨.polynomial 38, [4], ⟨13, true, (178959/500000)⟩⟩, ⟨.polynomial 39, [18], ⟨134, false, (650359/1000000)⟩⟩]
def state57 : List Endpoint := [⟨134, false, (650359/1000000)⟩, ⟨13, true, (178959/500000)⟩, ⟨189, true, (344757/1000000)⟩, ⟨148, true, (377631/1000000)⟩, ⟨347, true, (171369/500000)⟩, ⟨345, true, (303511/1000000)⟩, ⟨15, true, (178959/500000)⟩, ⟨45, true, (245251/500000)⟩] ++ kept57
theorem checked57 : replayWithCorners facts clauses kept57 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 40, [5], ⟨135, false, (696489/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 4,5, false⟩, [34, 48, 24, 55, 8, 20], ⟨456, true, (21633/200000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 3,4, false⟩, [24, 47, 13, 56, 58, 6], ⟨346, true, (20471/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,6, false⟩, [34, 46, 18, 56, 58, 52, 16], ⟨367, true, (147389/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [33, 2, 53, 1, 5, 24, 10], ⟨16, true, (405247/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,4, true⟩, [4, 48, 15, 14, 61, 39, 38], ⟨47, false, (144429/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [34, 49, 52, 27, 26, 12], ⟨17, true, (42981/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 1,8, false⟩, [34, 45, 15, 53, 10, 9], ⟨178, true, (158773/1000000)⟩⟩]
def state58 : List Endpoint := [⟨178, true, (158773/1000000)⟩, ⟨17, true, (42981/250000)⟩, ⟨47, false, (144429/250000)⟩, ⟨16, true, (405247/1000000)⟩, ⟨367, true, (147389/1000000)⟩, ⟨346, true, (20471/200000)⟩, ⟨456, true, (21633/200000)⟩, ⟨135, false, (696489/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [33, 45, 46, 48, 27, 6, 56], ⟨457, true, (163651/1000000)⟩⟩, ⟨.polynomial 58, [63, 25, 7], ⟨45, true, (49051/100000)⟩⟩, ⟨.polynomial 0, [64, 5, 57], ⟨14, true, (591247/1000000)⟩⟩, ⟨.polynomial 3, [64, 4, 54], ⟨15, true, (89481/250000)⟩⟩, ⟨.polynomial 41, [9, 8, 57], ⟨347, true, (42843/125000)⟩⟩, ⟨.polynomial 4, [4, 59, 56], ⟨145, true, (349651/1000000)⟩⟩, ⟨.polynomial 42, [6, 52, 49], ⟨189, true, (344773/1000000)⟩⟩, ⟨.polynomial 59, [71, 18, 4, 65, 15], ⟨48, true, (127369/500000)⟩⟩]
def state59 : List Endpoint := [⟨48, true, (127369/500000)⟩, ⟨189, true, (344773/1000000)⟩, ⟨145, true, (349651/1000000)⟩, ⟨347, true, (42843/125000)⟩, ⟨15, true, (89481/250000)⟩, ⟨14, true, (591247/1000000)⟩, ⟨45, true, (49051/100000)⟩, ⟨457, true, (163651/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨48, true, (127369/500000)⟩, ⟨189, true, (344773/1000000)⟩, ⟨145, true, (349651/1000000)⟩, ⟨347, true, (42843/125000)⟩, ⟨15, true, (89481/250000)⟩, ⟨14, true, (591247/1000000)⟩, ⟨45, true, (49051/100000)⟩, ⟨457, true, (163651/1000000)⟩, ⟨47, false, (144429/250000)⟩, ⟨479, true, (6807/50000)⟩, ⟨16, false, (134087/250000)⟩, ⟨145, false, (128349583603/250000000000)⟩, ⟨124, false, (207182603401/250000000000)⟩, ⟨49, false, (825016353523/1000000000000)⟩, ⟨14, false, (180587/250000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (293104303287/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (86252728991/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 3, 4, 5, 6, 7, 10, 24, 42, 44, 46, 48, 49, 52, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.polynomial 43, [32, 23, 31, 3, 8], ⟨346, true, (51179/500000)⟩⟩, ⟨.polynomial 8, [7, 26, 32, 3, 15], ⟨456, true, (13521/125000)⟩⟩, ⟨.polynomial 11, [7, 23, 6, 26, 13], ⟨17, true, (85969/500000)⟩⟩, ⟨.polynomial 18, [18, 8, 4, 34, 21, 3, 16], ⟨168, true, (95829/500000)⟩⟩, ⟨.polynomial 54, [38, 21, 9, 32, 37, 13, 16], ⟨79, true, (20197/200000)⟩⟩, ⟨.polynomial 60, [10, 21, 30, 0, 36, 22, 15], ⟨479, true, (27231/200000)⟩⟩, ⟨.polynomial 27, [36, 3, 27], ⟨15, true, (178969/500000)⟩⟩, ⟨.polynomial 56, [37, 2, 26], ⟨59, true, (57397/200000)⟩⟩]
def state60 : List Endpoint := [⟨59, true, (57397/200000)⟩, ⟨15, true, (178969/500000)⟩, ⟨479, true, (27231/200000)⟩, ⟨79, true, (20197/200000)⟩, ⟨168, true, (95829/500000)⟩, ⟨17, true, (85969/500000)⟩, ⟨456, true, (13521/125000)⟩, ⟨346, true, (51179/500000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 32, [7, 34, 6], ⟨345, true, (151763/500000)⟩⟩, ⟨.polynomial 34, [34, 31, 5], ⟨148, true, (188829/500000)⟩⟩, ⟨.polynomial 35, [34, 4, 27], ⟨149, true, (64431/200000)⟩⟩, ⟨.polynomial 39, [13], ⟨134, false, (650349/1000000)⟩⟩, ⟨.polynomial 40, [3], ⟨135, false, (348237/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [24, 34, 37, 20, 18, 6], ⟨17, true, (8597/50000)⟩⟩]
def state61 : List Endpoint := [⟨17, true, (8597/50000)⟩, ⟨135, false, (348237/500000)⟩, ⟨134, false, (650349/1000000)⟩, ⟨149, true, (64431/200000)⟩, ⟨148, true, (188829/500000)⟩, ⟨345, true, (151763/500000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[5]), (-1,[0]), ((-591247/1000000),[])]
def factor3 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-57397/200000),[])]
def factor4 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor5 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor6 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((650349/1000000),[])]
def factor7 : Polynomial := [(-1,[4, 5]), (1,[2, 5]), (-1,[2]), ((348237/500000),[])]
def factor8 : Polynomial := [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), ((650349/1000000),[])]
def factor9 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-64431/200000),[])]
def factor10 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[6, 13]), (-1,[5, 6]), (-1,[7, 12]), (1,[5, 12]), ((-279/1000),[])]
def factor13 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-8597/50000),[])]
def factor14 : Polynomial := [(-1,[4, 9]), (-1,[5, 8]), (1,[4, 5]), (1,[8]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[7]), (-1,[0]), (-1,[3, 6]), (1,[0, 6]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-93/1000),[])]
def factor18 : Polynomial := [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
namespace CoordinateRelation25
def rel : Relation := Relation.quad (0,5,9,1) [7] false
end CoordinateRelation25
def factor25 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[5, 12]), ((-449/1000),[])]
namespace CoordinateRelation26
def rel : Relation := Relation.quad (3,8,4,5) [6] false
end CoordinateRelation26
def factor26 : Polynomial := [((551/1000),[]), (-1,[2]), (-1,[3, 4]), (-1,[11]), (1,[2, 11]), (1,[3, 10])]
namespace CoordinateRelation27
def rel : Relation := Relation.quad (4,9,1,6) [7] false
end CoordinateRelation27
def factor27 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[3, 6]), (1,[13]), (1,[5, 12]), (-1,[3, 12]), ((-449/1000),[])]
namespace CoordinateRelation28
def rel : Relation := Relation.quad (4,9,1,8) [6, 7] false
end CoordinateRelation28
def factor28 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[3, 10]), (1,[13]), (1,[5, 12]), (-1,[3, 12]), ((-93/125),[])]
namespace CoordinateRelation29
def rel : Relation := Relation.quad (4,9,7,8) [6] false
end CoordinateRelation29
def factor29 : Polynomial := [(1,[8, 11]), (-1,[11]), (-1,[9, 10]), (1,[3, 10]), (-1,[8, 13]), (1,[13]), (1,[9, 12]), (-1,[3, 12]), ((-449/1000),[])]
namespace CoordinateRelation30
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation30
def factor30 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
def factor31 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-188829/500000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state61, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (591247/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((591247/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (57397/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((57397/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (650349/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((650349/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨135, false, (348237/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,1)) ≤ (((348237/500000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨145, true, (349651/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change (((349651/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,1)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (64431/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((64431/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨169, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,9) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (8597/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((8597/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨157, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,5,9,1) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation25.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation25.rel.index facts true).getD [] = (CoordinateRelation25.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation25.rel.terms) hs (by decide +kernel) hr
    unfold factor25
    norm_num [CoordinateRelation25.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (3,8,4,5) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation26.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation26.rel.index facts true).getD [] = (CoordinateRelation26.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation26.rel.terms) hs (by decide +kernel) hr
    unfold factor26
    norm_num [CoordinateRelation26.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (4,9,1,6) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation27.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation27.rel.index facts true).getD [] = (CoordinateRelation27.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation27.rel.terms) hs (by decide +kernel) hr
    unfold factor27
    norm_num [CoordinateRelation27.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (4,9,1,8) [6, 7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation28.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation28.rel.index facts true).getD [] = (CoordinateRelation28.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation28.rel.terms) hs (by decide +kernel) hr
    unfold factor28
    norm_num [CoordinateRelation28.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (4,9,7,8) [6] false (by decide +kernel)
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
  · have hr := signed_clause hs CoordinateRelation30.terms (by simpa [CoordinateRelation30.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation30.terms) hs (by decide +kernel) hr
    unfold factor30
    norm_num [CoordinateRelation30.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨148, true, (188829/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((188829/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((71527/500000),(238157/1000000)), ((6879/50000),(328567/1000000)), ((296237/500000),(191331/250000)), ((488087/1000000),(144283/250000)), ((570471/1000000),(367067/500000)), ((146831/200000),(819021/1000000)), ((669403/1000000),(99189/125000)), ((222387/500000),(253117/500000)), ((288613/1000000),(405259/1000000)), ((70929/100000),(800421/1000000)), ((843311/1000000),1), ((71527/500000),(91963/500000)), ((27533/125000),(384307/1000000)), ((119891/125000),1)]

def box0 : Box := [((27131/200000),(66501/250000)), ((1611/12500),(207421/500000)), ((541661/1000000),(12719/15625)), ((42697/100000),(25429/40000)), ((541661/1000000),(788723/1000000)), ((363451/500000),(857251/1000000)), ((12641/20000),(408813/500000)), ((51317/125000),(539011/1000000)), ((227239/1000000),(93941/200000)), ((333561/500000),(826629/1000000)), ((785773/1000000),1), ((67841/500000),(116581/500000)), ((137231/1000000),(228349/500000)), ((901741/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(27131/200000)⟩, ⟨1,1,true,(1611/12500)⟩, ⟨2,0,false,(66501/250000)⟩, ⟨2,5,true,(363451/500000)⟩, ⟨3,12,false,(228349/500000)⟩, ⟨4,11,true,(67841/500000)⟩, ⟨5,2,false,(12719/15625)⟩, ⟨5,10,true,(785773/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((27131/200000),(66501/250000)), ((1611/12500),(207421/500000)), ((541661/1000000),(12719/15625)), ((42697/100000),(309743/500000)), ((541661/1000000),(377319/500000)), ((363451/500000),(842661/1000000)), ((12641/20000),(408813/500000)), ((51317/125000),(539011/1000000)), ((227239/1000000),(93941/200000)), ((333561/500000),(826629/1000000)), ((785773/1000000),1), ((67841/500000),(116581/500000)), ((4089/25000),(414101/1000000)), ((456039/500000),1)]
def cutGroup1 : List Cut := [⟨6,3,false,(632859/1000000)⟩, ⟨7,4,false,(377319/500000)⟩, ⟨8,3,false,(625459/1000000)⟩, ⟨9,3,false,(309743/500000)⟩, ⟨9,12,true,(4089/25000)⟩, ⟨9,13,true,(456039/500000)⟩, ⟨10,5,false,(842661/1000000)⟩, ⟨10,12,false,(414101/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((27131/200000),(66501/250000)), ((1611/12500),(207421/500000)), ((541661/1000000),(12719/15625)), ((42697/100000),(309743/500000)), ((541661/1000000),(377319/500000)), ((363451/500000),(842661/1000000)), ((634661/1000000),(403887/500000)), ((20639/50000),(539011/1000000)), ((64927/250000),(93941/200000)), ((339511/500000),(163471/200000)), ((785773/1000000),1), ((67841/500000),(116581/500000)), ((184591/1000000),(414101/1000000)), ((456039/500000),1)]
def cutGroup2 : List Cut := [⟨11,6,false,(403887/500000)⟩, ⟨12,12,true,(184591/1000000)⟩, ⟨13,8,true,(121597/500000)⟩, ⟨14,9,false,(163471/200000)⟩, ⟨15,9,true,(339511/500000)⟩, ⟨16,7,true,(20639/50000)⟩, ⟨17,8,true,(64927/250000)⟩, ⟨18,6,true,(634661/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((135739/1000000),(66501/250000)), ((26529/200000),(399503/1000000)), ((541661/1000000),(807751/1000000)), ((42889/100000),(309743/500000)), ((554363/1000000),(377319/500000)), ((363451/500000),(104607/125000)), ((634661/1000000),(403887/500000)), ((20639/50000),(539011/1000000)), ((64927/250000),(93941/200000)), ((339511/500000),(163471/200000)), ((785773/1000000),1), ((135739/1000000),(116581/500000)), ((184591/1000000),(414101/1000000)), ((456039/500000),1)]
def cutGroup3 : List Cut := [⟨19,0,true,(135739/1000000)⟩, ⟨20,11,true,(135739/1000000)⟩, ⟨21,2,false,(807751/1000000)⟩, ⟨22,5,false,(104607/125000)⟩, ⟨23,1,true,(26529/200000)⟩, ⟨24,1,false,(399503/1000000)⟩, ⟨24,3,true,(42889/100000)⟩, ⟨25,4,true,(554363/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((223/1600),(66501/250000)), ((16667/125000),(399503/1000000)), ((554363/1000000),(399953/500000)), ((42889/100000),(309743/500000)), ((554363/1000000),(377319/500000)), ((363451/500000),(104607/125000)), ((634661/1000000),(403887/500000)), ((20639/50000),(527309/1000000)), ((64927/250000),(227439/500000)), ((339511/500000),(163471/200000)), ((785773/1000000),1), ((135739/1000000),(216077/1000000)), ((184591/1000000),(414101/1000000)), ((459831/500000),1)]
def cutGroup4 : List Cut := [⟨26,2,false,(399953/500000)⟩, ⟨27,7,false,(527309/1000000)⟩, ⟨28,11,false,(216077/1000000)⟩, ⟨28,13,true,(459831/500000)⟩, ⟨29,8,false,(227439/500000)⟩, ⟨30,2,true,(554363/1000000)⟩, ⟨0,0,true,(223/1600)⟩, ⟨1,1,true,(16667/125000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((223/1600),(245609/1000000)), ((16667/125000),(11547/31250)), ((281869/500000),(399953/500000)), ((22161/50000),(309743/500000)), ((554363/1000000),(372707/500000)), ((365311/500000),(104607/125000)), ((634661/1000000),(403887/500000)), ((20639/50000),(527309/1000000)), ((64927/250000),(227439/500000)), ((339511/500000),(163471/200000)), ((203029/250000),1), ((436/3125),(216077/1000000)), ((184591/1000000),(414101/1000000)), ((459831/500000),1)]
def cutGroup5 : List Cut := [⟨2,0,false,(245609/1000000)⟩, ⟨2,5,true,(365311/500000)⟩, ⟨4,1,false,(11547/31250)⟩, ⟨4,2,true,(281869/500000)⟩, ⟨4,11,true,(436/3125)⟩, ⟨5,10,true,(203029/250000)⟩, ⟨7,4,false,(372707/500000)⟩, ⟨31,3,true,(22161/50000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((223/1600),(245609/1000000)), ((16667/125000),(11547/31250)), ((281869/500000),(399953/500000)), ((22161/50000),(603173/1000000)), ((554363/1000000),(372707/500000)), ((365311/500000),(834173/1000000)), ((634661/1000000),(799419/1000000)), ((20639/50000),(527309/1000000)), ((64927/250000),(227439/500000)), ((692889/1000000),(202651/250000)), ((203029/250000),1), ((436/3125),(216077/1000000)), ((200269/1000000),(16007/40000)), ((933763/1000000),1)]
def cutGroup6 : List Cut := [⟨9,3,false,(603173/1000000)⟩, ⟨9,13,true,(933763/1000000)⟩, ⟨10,5,false,(834173/1000000)⟩, ⟨10,12,false,(16007/40000)⟩, ⟨11,6,false,(799419/1000000)⟩, ⟨12,12,true,(200269/1000000)⟩, ⟨14,9,false,(202651/250000)⟩, ⟨15,9,true,(692889/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((436/3125),(245609/1000000)), ((26961/200000),(11547/31250)), ((281869/500000),(799419/1000000)), ((22161/50000),(603173/1000000)), ((280753/500000),(372707/500000)), ((365311/500000),(207351/250000)), ((325897/500000),(799419/1000000)), ((425213/1000000),(527309/1000000)), ((272713/1000000),(227439/500000)), ((692889/1000000),(202651/250000)), ((203029/250000),1), ((436/3125),(216077/1000000)), ((200269/1000000),(16007/40000)), ((933763/1000000),1)]
def cutGroup7 : List Cut := [⟨16,7,true,(425213/1000000)⟩, ⟨17,8,true,(272713/1000000)⟩, ⟨18,6,true,(325897/500000)⟩, ⟨19,0,true,(436/3125)⟩, ⟨21,2,false,(799419/1000000)⟩, ⟨22,5,false,(207351/250000)⟩, ⟨23,1,true,(26961/200000)⟩, ⟨25,4,true,(280753/500000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((35727/250000),(245609/1000000)), ((13547/100000),(11547/31250)), ((281869/500000),(785571/1000000)), ((447863/1000000),(603173/1000000)), ((280753/500000),(372707/500000)), ((365311/500000),(207351/250000)), ((325897/500000),(799419/1000000)), ((425213/1000000),(129733/250000)), ((272713/1000000),(435249/1000000)), ((692889/1000000),(202651/250000)), ((203029/250000),1), ((436/3125),(203499/1000000)), ((200269/1000000),(16007/40000)), ((936021/1000000),1)]
def cutGroup8 : List Cut := [⟨26,2,false,(785571/1000000)⟩, ⟨27,7,false,(129733/250000)⟩, ⟨28,3,true,(447863/1000000)⟩, ⟨28,11,false,(203499/1000000)⟩, ⟨28,13,true,(936021/1000000)⟩, ⟨29,8,false,(435249/1000000)⟩, ⟨0,0,true,(35727/250000)⟩, ⟨1,1,true,(13547/100000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((35727/250000),(238157/1000000)), ((13547/100000),(328567/1000000)), ((296237/500000),(785571/1000000)), ((115839/250000),(603173/1000000)), ((280753/500000),(367067/500000)), ((146831/200000),(207351/250000)), ((325897/500000),(799419/1000000)), ((425213/1000000),(129733/250000)), ((272713/1000000),(435249/1000000)), ((692889/1000000),(202651/250000)), ((843311/1000000),1), ((71527/500000),(203499/1000000)), ((200269/1000000),(16007/40000)), ((936021/1000000),1)]
def cutGroup9 : List Cut := [⟨2,0,false,(238157/1000000)⟩, ⟨2,5,true,(146831/200000)⟩, ⟨4,1,false,(328567/1000000)⟩, ⟨4,2,true,(296237/500000)⟩, ⟨4,11,true,(71527/500000)⟩, ⟨5,10,true,(843311/1000000)⟩, ⟨7,4,false,(367067/500000)⟩, ⟨31,3,true,(115839/250000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((35727/250000),(238157/1000000)), ((13547/100000),(328567/1000000)), ((296237/500000),(785571/1000000)), ((115839/250000),(296721/500000)), ((280753/500000),(367067/500000)), ((146831/200000),(410471/500000)), ((325897/500000),(99189/125000)), ((425213/1000000),(129733/250000)), ((272713/1000000),(435249/1000000)), ((692889/1000000),(800421/1000000)), ((843311/1000000),1), ((71527/500000),(203499/1000000)), ((27533/125000),(384307/1000000)), ((947943/1000000),1)]
def cutGroup10 : List Cut := [⟨9,3,false,(296721/500000)⟩, ⟨9,5,false,(410471/500000)⟩, ⟨9,12,true,(10397/50000)⟩, ⟨9,13,true,(947943/1000000)⟩, ⟨10,12,false,(384307/1000000)⟩, ⟨11,6,false,(99189/125000)⟩, ⟨12,12,true,(27533/125000)⟩, ⟨14,9,false,(800421/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((71527/500000),(238157/1000000)), ((13547/100000),(328567/1000000)), ((296237/500000),(785571/1000000)), ((115839/250000),(144283/250000)), ((570091/1000000),(367067/500000)), ((146831/200000),(819021/1000000)), ((669403/1000000),(99189/125000)), ((222387/500000),(129733/250000)), ((288613/1000000),(435249/1000000)), ((70929/100000),(800421/1000000)), ((843311/1000000),1), ((71527/500000),(203499/1000000)), ((27533/125000),(384307/1000000)), ((947943/1000000),1)]
def cutGroup11 : List Cut := [⟨15,9,true,(70929/100000)⟩, ⟨16,3,false,(144283/250000)⟩, ⟨16,7,true,(222387/500000)⟩, ⟨17,8,true,(288613/1000000)⟩, ⟨18,6,true,(669403/1000000)⟩, ⟨19,0,true,(71527/500000)⟩, ⟨22,4,true,(570091/1000000)⟩, ⟨22,5,false,(819021/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def cutGroup12 : List Cut := [⟨23,1,true,(6879/50000)⟩, ⟨25,4,true,(570471/1000000)⟩, ⟨26,2,false,(191331/250000)⟩, ⟨27,7,false,(253117/500000)⟩, ⟨28,3,true,(488087/1000000)⟩, ⟨28,11,false,(91963/500000)⟩, ⟨28,13,true,(119891/125000)⟩, ⟨29,8,false,(405259/1000000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state61, e.Holds (areaVars W)) :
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
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 6)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hAEP hAQS hBFP hBQS hCFP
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
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hkept20 := retain_endpoints hstate19 retainChecked20
  have hstate20 := replayWithCorners_sound hs hx hr hkept20 checked20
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
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hkept46 := retain_endpoints hstate45 retainChecked46
  have hstate46 := replayWithCorners_sound hs hx hr hkept46 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hkept50 := retain_endpoints hstate49 retainChecked50
  have hstate50 := replayWithCorners_sound hs hx hr hkept50 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hkept54 := retain_endpoints hstate53 retainChecked54
  have hstate54 := replayWithCorners_sound hs hx hr hkept54 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hkept57 := retain_endpoints hstate56 retainChecked57
  have hstate57 := replayWithCorners_sound hs hx hr hkept57 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hkept60 := retain_endpoints hstate59 retainChecked60
  have hstate60 := replayWithCorners_sound hs hx hr hkept60 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  exact coordinate_bounds p hbox hs hstate61


end Stage1

namespace Stage2

def facts : List SFact := [Bracket.fact (9,3,7) false, Bracket.fact (8,9,6) false, Bracket.fact (7,8,9) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,1,6) true, Bracket.fact (3,6,9) true, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,4,7) true, Bracket.fact (2,4,6) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,6,8) false, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (2,5,6) false, Bracket.fact (2,7,9) true, Bracket.fact (3,5,6) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 6)
    (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) true :: Bracket.fact (0,7,9) true :: Bracket.fact (2,5,6) false :: Bracket.fact (2,7,9) true :: Bracket.fact (3,5,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) true hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) false hCFP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-137261016021/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-347869259283/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 7 false
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((-13350413219/40000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,4,7) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,6,8) false) := by
    apply Bracket.fact_intro (0,6,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 6 8 true
            [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10])] ((-10527239149/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,6,8) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-189798141337/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (0,6,9) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-206481706483/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (0,7,8) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,4,6) true) := by
    apply Bracket.fact_intro (2,4,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 6 false
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((-627830757/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,4,6) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-215989652613/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,4,7) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,5,7) true) := by
    apply Bracket.fact_intro (2,5,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 5 7 false
            [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1])] ((-3936625739/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,5,7) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-198182256219/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,1,6) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-50081530599/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (2,1,7) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-71714636893/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb12 := (Bracket.fact (2,6,8) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (2,6,9) true) := by
    apply Bracket.fact_intro (2,6,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((-37335983481/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (2,6,9) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-43874639871/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb14 := (Bracket.fact (2,7,8) false) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-169603336737/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (3,5,7) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (3,6,9) true) := by
    apply Bracket.fact_intro (3,6,9) true
    have hl := p.domain.abs_clearance (a := 3) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 6 9 false
            [(-1,[6, 13]), (1,[2, 13]), (1,[7, 12]), (-1,[2, 7])] ((-36772727579/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb16 := (Bracket.fact (3,6,9) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-1020721537/31250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb17 := (Bracket.fact (4,1,6) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((28207488673/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb18 := (Bracket.fact (5,6,8) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-11829897003/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb19 := (Bracket.fact (5,7,8) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (7,8,9) true) := by
    apply Bracket.fact_intro (7,8,9) true
    have hl := p.domain.abs_clearance (a := 7) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 7 8 9 false
            [(-1,[10, 13]), (1,[9, 10]), (1,[8, 13]), (1,[11, 12]), (-1,[8, 11]), (-1,[9, 12])] ((52087689401/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb20 := (Bracket.fact (7,8,9) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (8,9,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 3) (V 6) (V 7) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 7 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 3) (j := 6) (k := 7) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.2.2.2.2.2.2.2
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 8 9 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,6)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (1,8,6)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (8,9,6) false
    exact h
  let tb21 := (Bracket.fact (8,9,6) false) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  have hf21 : SFact.Holds W (Bracket.fact (9,3,7) false) := by
    apply Bracket.fact_intro (9,3,7) false
    change sarea (W 9) (W 3) (W 7) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 9 3 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (9,3,7)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (9,3,7) true) :: tb21
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (9,3,7) true hp,ht21⟩
    have hl := p.domain.triangle_checked (t := (3,4,9)) (sg := true) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 9 true
          [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((15558507543/25000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb22 := (Bracket.fact (9,3,7) false) :: tb21
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    List.forall_mem_cons.mpr ⟨hf21,ht21⟩
  exact ht22

def seeds : List Endpoint := [⟨189, false, (493009252007/1000000000000)⟩, ⟨179, false, (11729187241/100000000000)⟩, ⟨169, false, (322162341607/1000000000000)⟩, ⟨168, false, (276837450281/1000000000000)⟩, ⟨589, false, (112806329043/250000000000)⟩, ⟨159, false, (2732195403/20000000000)⟩, ⟨158, false, (349896170767/500000000000)⟩, ⟨156, false, (211697814347/500000000000)⟩, ⟨149, false, (90102663719/250000000000)⟩, ⟨145, false, (55811485639/125000000000)⟩, ⟨347, false, (250780137549/500000000000)⟩, ⟨249, false, (205515753623/250000000000)⟩, ⟨239, false, (19617/31250)⟩, ⟨236, false, (4965396189/15625000000)⟩, ⟨235, false, (19617/31250)⟩, ⟨234, false, (2830399611/7812500000)⟩, ⟨89, false, (428473/500000)⟩, ⟨68, false, (18159/50000)⟩, ⟨19, false, (259778849869/1000000000000)⟩, ⟨58, false, (428473/500000)⟩, ⟨49, false, (97618456411/125000000000)⟩, ⟨14, false, (675967/1000000)⟩, ⟨45, false, (660114679457/1000000000000)⟩, ⟨38, false, (103013271253/500000000000)⟩, ⟨35, false, (38043107287/50000000000)⟩, ⟨23, false, (4671925869/31250000000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (169603336737/1000000000000)⟩, ⟨356, true, (93/1000)⟩, ⟨349, true, (411053767007/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (68439277139/200000000000)⟩, ⟨134, true, (34114578373/62500000000)⟩, ⟨279, true, (93/1000)⟩, ⟨125, true, (91077818421/200000000000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (215989652613/500000000000)⟩, ⟨124, true, (163326293861/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (123989582393/200000000000)⟩, ⟨67, true, (6460538333/31250000000)⟩, ⟨18, true, (209140284689/500000000000)⟩, ⟨17, true, (71575735387/500000000000)⟩, ⟨16, true, (166011274597/500000000000)⟩, ⟨59, true, (279/1000)⟩, ⟨58, true, (336703897487/500000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (153509718559/500000000000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨37, true, (347869259283/1000000000000)⟩, ⟨35, true, (587233831529/1000000000000)⟩, ⟨34, true, (173738540821/500000000000)⟩, ⟨29, true, (17973138397/125000000000)⟩, ⟨27, true, (59594996491/500000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (99753394557/500000000000)⟩, ⟨24, true, (9526182007/50000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (493009252007/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 1 8 9 true
              [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12])] ((493009252007/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (1,7,9) true (11729187241/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 1 7 9 true
              [(1,[8, 13]), (-1,[5, 8]), (-1,[9, 12]), (1,[5, 12])] ((11729187241/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (1,6,9) true (322162341607/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 1 6 9 true
              [(1,[6, 13]), (-1,[5, 6]), (-1,[7, 12]), (1,[5, 12])] ((322162341607/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (1,6,8) false (276837450281/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 1 6 8 false
              [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((276837450281/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,8,9) false (112806329043/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((112806329043/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,9) false (2732195403/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 1 9 false
              [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12])] ((2732195403/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (349896170767/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((349896170767/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,6) true (211697814347/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 1 6 true
              [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6])] ((211697814347/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (90102663719/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((90102663719/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (55811485639/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((55811485639/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,7) true (250780137549/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 7 true
              [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3])] ((250780137549/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (205515753623/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((205515753623/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (19617/31250) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((19617/31250))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,6) true (4965396189/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 6 true
              [(1,[2, 7]), (-1,[1, 7])] ((4965396189/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (19617/31250) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((19617/31250))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (2830399611/7812500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((2830399611/7812500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (428473/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((428473/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,6,8) false (18159/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 6 8 false
              [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10])] ((18159/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,9) false (259778849869/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 1 9 false
              [(1,[5, 12]), (-1,[0, 12])] ((259778849869/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (428473/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((428473/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (97618456411/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((97618456411/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (675967/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((675967/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (660114679457/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((660114679457/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (103013271253/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((103013271253/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (38043107287/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((38043107287/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,3) true (4671925869/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 3 true
              [(-1,[0, 1]), (1,[0, 2])] ((4671925869/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,8) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,7) true (169603336737/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 7 false
              [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-169603336737/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,9) true (411053767007/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-411053767007/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (68439277139/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-68439277139/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (34114578373/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-34114578373/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (91077818421/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-91077818421/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,7) true (215989652613/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 7 false
              [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-215989652613/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,1) true (163326293861/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-163326293861/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,8,9) true (123989582393/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 8 9 false
              [(-1,[10, 13]), (1,[0, 10]), (1,[11, 12]), (-1,[0, 12])] ((-123989582393/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,6,7) true (6460538333/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 6 7 false
              [(-1,[6, 9]), (1,[0, 6]), (1,[7, 8]), (-1,[0, 8])] ((-6460538333/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,1,8) false (209140284689/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 1 8 true
              [(-1,[5, 10]), (1,[0, 10])] ((-209140284689/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,1,7) false (71575735387/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 1 7 true
              [(-1,[5, 8]), (1,[0, 8])] ((-71575735387/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,1,6) false (166011274597/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 1 6 true
              [(-1,[5, 6]), (1,[0, 6])] ((-166011274597/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (336703897487/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-336703897487/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,6) false (153509718559/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 6 true
              [(1,[4, 7]), (-1,[0, 4]), (-1,[6]), (1,[0, 6])] ((-153509718559/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,7) true (347869259283/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 7 false
              [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-347869259283/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (587233831529/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-587233831529/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (173738540821/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-173738540821/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,9) true (17973138397/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 9 false
              [(-1,[1, 13]), (1,[0, 1]), (-1,[0, 12])] ((-17973138397/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,7) true (59594996491/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 7 false
              [(-1,[1, 9]), (1,[0, 1]), (-1,[0, 8])] ((-59594996491/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (99753394557/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-99753394557/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,4) true (9526182007/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-9526182007/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,4,1) 6
def clause : Clause := [[(1,[14]), (-1,[46]), (-1,[146]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,4,7) 6
def clause : Clause := [[(1,[47]), (-1,[46]), (-1,[467]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.fan (2,3,9) 7
def clause : Clause := [[(1,[239]), (-1,[237]), (-1,[379]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,2,4,8⟩
def clause : Clause := [[(-1,[23, 348]), (-1,[34, 238]), (1,[38, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,0,5,7,8⟩
def clause : Clause := [[(1,[35, 378]), (-1,[37, 358]), (-1,[38, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,0,2,1,6⟩
def clause : Clause := [[(-1,[24, 146]), (1,[14, 246]), (-1,[46, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,0,3,1,6⟩
def clause : Clause := [[(-1,[34, 146]), (1,[14, 346]), (-1,[46, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨4,0,3,7,8⟩
def clause : Clause := [[(-1,[34, 478]), (-1,[47, 348]), (1,[48, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨4,0,1,6,9⟩
def clause : Clause := [[(1,[14, 469]), (-1,[46, 149]), (-1,[49, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨5,0,3,1,8⟩
def clause : Clause := [[(-1,[35, 158]), (-1,[15, 358]), (1,[58, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨5,3,1,6,8⟩
def clause : Clause := [[(-1,[135, 568]), (-1,[356, 158]), (1,[358, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨1,2,4,5,7⟩
def clause : Clause := [[(-1,[124, 157]), (-1,[125, 147]), (1,[127, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(-1,[134, 157]), (-1,[135, 147]), (1,[137, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨1,5,6,8,9⟩
def clause : Clause := [[(1,[156, 189]), (-1,[158, 169]), (1,[159, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨6,0,4,5,1⟩
def clause : Clause := [[(-1,[46, 156]), (-1,[56, 146]), (1,[16, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨6,5,1,8,9⟩
def clause : Clause := [[(-1,[156, 689]), (-1,[568, 169]), (1,[569, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨7,0,2,3,9⟩
def clause : Clause := [[(-1,[27, 379]), (-1,[37, 279]), (1,[79, 237])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨7,0,4,6,9⟩
def clause : Clause := [[(-1,[47, 679]), (1,[67, 479]), (-1,[79, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨7,2,3,4,9⟩
def clause : Clause := [[(1,[237, 479]), (-1,[247, 379]), (-1,[279, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.plucker ⟨7,2,3,1,9⟩
def clause : Clause := [[(1,[237, 179]), (-1,[127, 379]), (-1,[279, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.plucker ⟨7,2,4,6,9⟩
def clause : Clause := [[(-1,[247, 679]), (1,[267, 479]), (-1,[279, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.plucker ⟨7,3,4,8,9⟩
def clause : Clause := [[(1,[347, 789]), (-1,[378, 479]), (-1,[379, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.plucker ⟨7,4,5,1,9⟩
def clause : Clause := [[(1,[457, 179]), (-1,[147, 579]), (-1,[479, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.plucker ⟨7,4,5,8,9⟩
def clause : Clause := [[(-1,[457, 789]), (-1,[478, 579]), (1,[479, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.plucker ⟨7,4,1,6,9⟩
def clause : Clause := [[(-1,[147, 679]), (-1,[467, 179]), (1,[479, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.plucker ⟨7,4,1,8,9⟩
def clause : Clause := [[(-1,[147, 789]), (-1,[478, 179]), (1,[479, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.plucker ⟨8,0,3,5,1⟩
def clause : Clause := [[(-1,[38, 158]), (1,[58, 138]), (-1,[18, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.plucker ⟨8,0,5,6,9⟩
def clause : Clause := [[(-1,[58, 689]), (1,[68, 589]), (-1,[89, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.plucker ⟨8,3,5,1,7⟩
def clause : Clause := [[(-1,[358, 178]), (-1,[138, 578]), (1,[378, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.plucker ⟨8,3,5,1,9⟩
def clause : Clause := [[(-1,[358, 189]), (-1,[138, 589]), (1,[389, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.plucker ⟨8,5,1,6,9⟩
def clause : Clause := [[(-1,[158, 689]), (-1,[568, 189]), (1,[589, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.plucker ⟨9,0,2,4,7⟩
def clause : Clause := [[(-1,[29, 479]), (-1,[49, 279]), (1,[79, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.plucker ⟨9,0,3,4,7⟩
def clause : Clause := [[(1,[39, 479]), (-1,[49, 379]), (-1,[79, 349])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.plucker ⟨9,0,3,4,8⟩
def clause : Clause := [[(-1,[39, 489]), (-1,[49, 389]), (1,[89, 349])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.plucker ⟨9,0,3,5,8⟩
def clause : Clause := [[(-1,[39, 589]), (-1,[59, 389]), (1,[89, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.plucker ⟨9,0,4,6,7⟩
def clause : Clause := [[(-1,[49, 679]), (1,[69, 479]), (-1,[79, 469])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.plucker ⟨9,2,3,4,7⟩
def clause : Clause := [[(1,[239, 479]), (-1,[249, 379]), (-1,[279, 349])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.plucker ⟨9,2,3,4,8⟩
def clause : Clause := [[(-1,[239, 489]), (-1,[249, 389]), (1,[289, 349])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.plucker ⟨9,2,3,7,8⟩
def clause : Clause := [[(1,[239, 789]), (-1,[279, 389]), (-1,[289, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.plucker ⟨9,3,4,6,7⟩
def clause : Clause := [[(1,[349, 679]), (-1,[369, 479]), (-1,[379, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.plucker ⟨9,1,6,7,8⟩
def clause : Clause := [[(-1,[169, 789]), (-1,[179, 689]), (1,[189, 679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.six 0 2 4 1 7 9
def clause : Clause := [[(-1,[147, 29]), (-1,[179, 24]), (-1,[479, 12]), (1,[149, 27])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.six 0 3 5 6 8 9
def clause : Clause := [[(-1,[568, 39]), (-1,[689, 35]), (1,[589, 36]), (-1,[569, 38])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.six 0 4 3 5 6 8
def clause : Clause := [[(-1,[356, 48]), (-1,[568, 34]), (1,[368, 45]), (-1,[358, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.six 0 4 3 5 6 9
def clause : Clause := [[(-1,[356, 49]), (-1,[569, 34]), (1,[369, 45]), (-1,[359, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.six 0 5 2 3 4 7
def clause : Clause := [[(-1,[234, 57]), (-1,[347, 25]), (1,[247, 35]), (-1,[237, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.six 0 5 2 4 7 9
def clause : Clause := [[(1,[247, 59]), (-1,[479, 25]), (-1,[279, 45]), (-1,[249, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.six 0 5 3 4 7 8
def clause : Clause := [[(1,[347, 58]), (-1,[478, 35]), (-1,[378, 45]), (-1,[348, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.six 0 6 3 4 7 8
def clause : Clause := [[(1,[347, 68]), (-1,[478, 36]), (-1,[378, 46]), (-1,[348, 67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.six 2 3 0 4 1 9
def clause : Clause := [[(-1,[14, 239]), (-1,[149, 23]), (1,[19, 234]), (1,[49, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.six 2 3 0 5 8 9
def clause : Clause := [[(-1,[58, 239]), (1,[589, 23]), (1,[89, 235]), (-1,[59, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.six 2 3 5 6 8 9
def clause : Clause := [[(-1,[568, 239]), (-1,[689, 235]), (1,[589, 236]), (-1,[569, 238])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.six 2 3 1 7 8 9
def clause : Clause := [[(-1,[178, 239]), (-1,[789, 123]), (1,[189, 237]), (-1,[179, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.six 2 4 1 6 7 9
def clause : Clause := [[(-1,[167, 249]), (-1,[679, 124]), (-1,[179, 246]), (1,[169, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.six 2 4 1 6 8 9
def clause : Clause := [[(1,[168, 249]), (-1,[689, 124]), (-1,[189, 246]), (-1,[169, 248])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.six 2 4 1 7 8 9
def clause : Clause := [[(-1,[178, 249]), (-1,[789, 124]), (1,[189, 247]), (1,[179, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 2 7 0 3 4 6
def clause : Clause := [[(-1,[34, 267]), (-1,[346, 27]), (-1,[46, 237]), (1,[36, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 2 7 0 3 6 8
def clause : Clause := [[(1,[36, 278]), (-1,[368, 27]), (-1,[68, 237]), (-1,[38, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 2 7 0 5 8 9
def clause : Clause := [[(1,[58, 279]), (-1,[589, 27]), (1,[89, 257]), (-1,[59, 278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 2 7 3 4 5 6
def clause : Clause := [[(1,[345, 267]), (-1,[456, 237]), (-1,[356, 247]), (-1,[346, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 3 4 5 1 8 9
def clause : Clause := [[(1,[158, 349]), (-1,[189, 345]), (-1,[589, 134]), (-1,[159, 348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause]
theorem clauses_hold (_p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [66, 60, 41], ⟨14, true, (259011/500000)⟩⟩, ⟨.polynomial 0, [22, 67, 42], ⟨16, false, (489967/1000000)⟩⟩, ⟨.polynomial 1, [68, 59, 40], ⟨47, true, (392737/1000000)⟩⟩, ⟨.polynomial 2, [23, 69, 40], ⟨69, false, (148737/250000)⟩⟩, ⟨.polynomial 3, [67, 63, 38], ⟨15, true, (329151/1000000)⟩⟩, ⟨.polynomial 4, [17, 55, 47], ⟨237, false, (27609/62500)⟩⟩, ⟨.polynomial 5, [14, 46, 34], ⟨479, false, (174411/1000000)⟩⟩, ⟨.polynomial 6, [82, 54, 76, 62, 30], ⟨234, true, (19883/100000)⟩⟩]
def state0 : List Endpoint := [⟨234, true, (19883/100000)⟩, ⟨479, false, (174411/1000000)⟩, ⟨237, false, (27609/62500)⟩, ⟨15, true, (329151/1000000)⟩, ⟨69, false, (148737/250000)⟩, ⟨47, true, (392737/1000000)⟩, ⟨16, false, (489967/1000000)⟩, ⟨14, true, (259011/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [83, 51, 76, 63, 22], ⟨38, true, (32083/250000)⟩⟩, ⟨.polynomial 8, [76, 52, 0, 53, 33], ⟨378, true, (78083/500000)⟩⟩, ⟨.polynomial 9, [84, 51, 76, 64, 31], ⟨246, true, (58047/500000)⟩⟩, ⟨.polynomial 10, [80, 52, 77, 60, 32], ⟨346, true, (61451/500000)⟩⟩, ⟨.polynomial 11, [81, 48, 9, 59, 22], ⟨48, true, (26611/100000)⟩⟩, ⟨.polynomial 12, [79, 52, 78, 54, 34], ⟨469, true, (66933/500000)⟩⟩, ⟨.polynomial 13, [82, 47, 9, 57, 33], ⟨135, true, (36421/62500)⟩⟩, ⟨.polynomial 14, [0, 46, 60, 48, 22], ⟨358, true, (140219/500000)⟩⟩]
def state1 : List Endpoint := [⟨358, true, (140219/500000)⟩, ⟨135, true, (36421/62500)⟩, ⟨469, true, (66933/500000)⟩, ⟨48, true, (26611/100000)⟩, ⟨346, true, (61451/500000)⟩, ⟨246, true, (58047/500000)⟩, ⟨378, true, (78083/500000)⟩, ⟨38, true, (32083/250000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [70, 50, 67, 56, 25], ⟨127, true, (23093/100000)⟩⟩, ⟨.polynomial 16, [66, 51, 2, 57, 26], ⟨137, true, (23507/100000)⟩⟩, ⟨.polynomial 17, [51, 47, 23, 21, 18], ⟨156, true, (316033/1000000)⟩⟩, ⟨.polynomial 17, [52, 48, 24, 22, 26], ⟨189, true, (183997/500000)⟩⟩, ⟨.polynomial 18, [86, 1, 84, 61, 18], ⟨456, true, (5913/50000)⟩⟩, ⟨.polynomial 19, [2, 47, 52, 50, 24], ⟨569, true, (199893/1000000)⟩⟩, ⟨.polynomial 20, [93, 64, 89, 72, 16], ⟨79, true, (98329/1000000)⟩⟩, ⟨.polynomial 21, [20, 50, 0, 61, 16], ⟨67, true, (261847/1000000)⟩⟩]
def state2 : List Endpoint := [⟨67, true, (261847/1000000)⟩, ⟨79, true, (98329/1000000)⟩, ⟨569, true, (199893/1000000)⟩, ⟨456, true, (5913/50000)⟩, ⟨189, true, (183997/500000)⟩, ⟨156, true, (316033/1000000)⟩, ⟨137, true, (23507/100000)⟩, ⟨127, true, (23093/100000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 22, [77, 66, 74, 72, 17], ⟨237, true, (51601/125000)⟩⟩, ⟨.polynomial 22, [78, 67, 75, 73, 19], ⟨479, true, (81493/500000)⟩⟩, ⟨.polynomial 22, [20, 19, 76, 74, 68], ⟨247, false, (97249/200000)⟩⟩, ⟨.polynomial 22, [21, 20, 80, 69, 75], ⟨279, false, (26937/250000)⟩⟩, ⟨.polynomial 22, [22, 21, 81, 70, 78], ⟨347, false, (198231/500000)⟩⟩, ⟨.polynomial 23, [12, 71, 79, 11, 23], ⟨179, true, (49053/500000)⟩⟩, ⟨.polynomial 24, [83, 57, 80, 68, 23], ⟨267, true, (279931/1000000)⟩⟩, ⟨.polynomial 25, [21, 5, 73, 67, 2], ⟨789, true, (64823/500000)⟩⟩]
def state3 : List Endpoint := [⟨789, true, (64823/500000)⟩, ⟨267, true, (279931/1000000)⟩, ⟨179, true, (49053/500000)⟩, ⟨347, false, (198231/500000)⟩, ⟨279, false, (26937/250000)⟩, ⟨247, false, (97249/200000)⟩, ⟨479, true, (81493/500000)⟩, ⟨237, true, (51601/125000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 26, [72, 62, 6, 66, 33], ⟨457, true, (202969/1000000)⟩⟩, ⟨.polynomial 27, [0, 1, 69, 63, 26], ⟨578, true, (299643/1000000)⟩⟩, ⟨.polynomial 28, [74, 61, 72, 4, 27], ⟨167, true, (50951/500000)⟩⟩, ⟨.polynomial 29, [75, 3, 71, 5, 28], ⟨178, true, (226067/1000000)⟩⟩, ⟨.polynomial 30, [27, 69, 94, 20, 55], ⟨138, true, (240813/1000000)⟩⟩, ⟨.polynomial 31, [99, 63, 93, 68, 54], ⟨589, true, (331191/1000000)⟩⟩, ⟨.polynomial 32, [22, 2, 1, 4, 44], ⟨378, true, (48427/250000)⟩⟩, ⟨.polynomial 33, [23, 19, 2, 1, 45], ⟨389, true, (261441/1000000)⟩⟩]
def state4 : List Endpoint := [⟨389, true, (261441/1000000)⟩, ⟨378, true, (48427/250000)⟩, ⟨589, true, (331191/1000000)⟩, ⟨138, true, (240813/1000000)⟩, ⟨178, true, (226067/1000000)⟩, ⟨167, true, (50951/500000)⟩, ⟨578, true, (299643/1000000)⟩, ⟨457, true, (202969/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨389, true, (261441/1000000)⟩, ⟨378, true, (48427/250000)⟩, ⟨178, true, (226067/1000000)⟩, ⟨167, true, (50951/500000)⟩, ⟨267, true, (279931/1000000)⟩, ⟨179, true, (49053/500000)⟩, ⟨347, false, (198231/500000)⟩, ⟨279, false, (26937/250000)⟩, ⟨247, false, (97249/200000)⟩, ⟨479, true, (81493/500000)⟩, ⟨237, true, (51601/125000)⟩, ⟨67, true, (261847/1000000)⟩, ⟨569, true, (199893/1000000)⟩, ⟨456, true, (5913/50000)⟩, ⟨189, true, (183997/500000)⟩, ⟨358, true, (140219/500000)⟩, ⟨469, true, (66933/500000)⟩, ⟨48, true, (26611/100000)⟩, ⟨346, true, (61451/500000)⟩, ⟨246, true, (58047/500000)⟩, ⟨38, true, (32083/250000)⟩, ⟨234, true, (19883/100000)⟩, ⟨479, false, (174411/1000000)⟩, ⟨237, false, (27609/62500)⟩, ⟨69, false, (148737/250000)⟩, ⟨14, true, (259011/500000)⟩, ⟨189, false, (493009252007/1000000000000)⟩, ⟨179, false, (11729187241/100000000000)⟩, ⟨169, false, (322162341607/1000000000000)⟩, ⟨168, false, (276837450281/1000000000000)⟩, ⟨589, false, (112806329043/250000000000)⟩, ⟨158, false, (349896170767/500000000000)⟩, ⟨149, false, (90102663719/250000000000)⟩, ⟨249, false, (205515753623/250000000000)⟩, ⟨239, false, (19617/31250)⟩, ⟨236, false, (4965396189/15625000000)⟩, ⟨234, false, (2830399611/7812500000)⟩, ⟨89, false, (428473/500000)⟩, ⟨68, false, (18159/50000)⟩, ⟨19, false, (259778849869/1000000000000)⟩, ⟨58, false, (428473/500000)⟩, ⟨49, false, (97618456411/125000000000)⟩, ⟨45, false, (660114679457/1000000000000)⟩, ⟨23, false, (4671925869/31250000000)⟩, ⟨689, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨489, true, (279/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨349, true, (411053767007/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (68439277139/200000000000)⟩, ⟨134, true, (34114578373/62500000000)⟩, ⟨279, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (163326293861/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (587233831529/1000000000000)⟩, ⟨34, true, (173738540821/500000000000)⟩, ⟨29, true, (17973138397/125000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (99753394557/500000000000)⟩, ⟨24, true, (9526182007/50000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 4, 5, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 24, 26, 27, 28, 29, 31, 32, 33, 34, 36, 39, 40, 41, 42, 43, 44, 46, 48, 51, 52, 53, 55, 56, 57, 58, 59, 60, 62, 65, 66, 69, 71, 72, 73, 75, 76, 79, 80, 82, 85, 86, 87, 88, 89, 90, 92, 94, 95, 101, 103, 105, 106, 108, 109, 110, 112, 113, 114, 115] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 34, [48, 44, 46, 14, 29], ⟨589, true, (356763/1000000)⟩⟩, ⟨.polynomial 35, [70, 10, 66, 60, 34], ⟨79, true, (107019/1000000)⟩⟩, ⟨.polynomial 36, [67, 55, 0, 57, 24], ⟨39, true, (15557/25000)⟩⟩, ⟨.polynomial 37, [0, 52, 68, 3, 40], ⟨349, true, (414327/1000000)⟩⟩, ⟨.polynomial 38, [1, 3, 67, 4, 41], ⟨359, true, (68837/200000)⟩⟩, ⟨.polynomial 39, [29, 27, 3, 21, 70], ⟨679, false, (32219/250000)⟩⟩, ⟨.polynomial 40, [66, 59, 65, 2, 28], ⟨239, true, (118197/200000)⟩⟩, ⟨.polynomial 40, [67, 60, 66, 3, 41], ⟨479, true, (82099/500000)⟩⟩]
def state5 : List Endpoint := [⟨479, true, (82099/500000)⟩, ⟨239, true, (118197/200000)⟩, ⟨679, false, (32219/250000)⟩, ⟨359, true, (68837/200000)⟩, ⟨349, true, (414327/1000000)⟩, ⟨39, true, (15557/25000)⟩, ⟨79, true, (107019/1000000)⟩, ⟨589, true, (356763/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 40, [42, 30, 67, 4, 61], ⟨249, false, (95367/125000)⟩⟩, ⟨.polynomial 40, [43, 31, 69, 62, 68], ⟨349, false, (483263/1000000)⟩⟩, ⟨.polynomial 41, [3, 59, 70, 10, 0], ⟨289, true, (358319/500000)⟩⟩, ⟨.polynomial 42, [70, 11, 0, 64, 45], ⟨789, true, (144901/1000000)⟩⟩, ⟨.polynomial 43, [2, 6, 65, 28, 4], ⟨369, false, (75871/250000)⟩⟩, ⟨.polynomial 44, [58, 1, 18, 57, 39], ⟨679, true, (100507/1000000)⟩⟩, ⟨.polynomial 45, [66, 83, 19, 86, 6, 84, 46], ⟨27, true, (131333/1000000)⟩⟩, ⟨.polynomial 46, [61, 12, 59, 82, 27, 35, 45], ⟨36, true, (153069/500000)⟩⟩]
def state6 : List Endpoint := [⟨36, true, (153069/500000)⟩, ⟨27, true, (131333/1000000)⟩, ⟨679, true, (100507/1000000)⟩, ⟨369, false, (75871/250000)⟩, ⟨789, true, (144901/1000000)⟩, ⟨289, true, (358319/500000)⟩, ⟨349, false, (483263/1000000)⟩, ⟨249, false, (95367/125000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 47, [70, 33, 62, 84, 31, 82, 58], ⟨368, true, (62977/500000)⟩⟩, ⟨.polynomial 48, [71, 82, 29, 85, 12, 83, 4], ⟨45, true, (136753/250000)⟩⟩, ⟨.polynomial 49, [39, 82, 75, 89, 28, 0, 26], ⟨35, true, (642829/1000000)⟩⟩, ⟨.polynomial 50, [11, 90, 78, 1, 79, 83, 27], ⟨59, true, (38091/125000)⟩⟩, ⟨.polynomial 51, [70, 1, 21, 2, 76, 84, 26], ⟨58, true, (148291/200000)⟩⟩, ⟨.polynomial 52, [71, 5, 22, 87, 77, 32, 27], ⟨68, true, (161149/500000)⟩⟩, ⟨.polynomial 52, [28, 60, 23, 88, 78, 33, 72], ⟨36, false, (45529/125000)⟩⟩, ⟨.polynomial 53, [48, 16, 74, 96, 62, 59, 64], ⟨123, true, (12189/40000)⟩⟩]
def state7 : List Endpoint := [⟨123, true, (12189/40000)⟩, ⟨36, false, (45529/125000)⟩, ⟨68, true, (161149/500000)⟩, ⟨58, true, (148291/200000)⟩, ⟨59, true, (38091/125000)⟩, ⟨35, true, (642829/1000000)⟩, ⟨45, true, (136753/250000)⟩, ⟨368, true, (62977/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨123, true, (12189/40000)⟩, ⟨36, false, (45529/125000)⟩, ⟨68, true, (161149/500000)⟩, ⟨58, true, (148291/200000)⟩, ⟨59, true, (38091/125000)⟩, ⟨368, true, (62977/500000)⟩, ⟨27, true, (131333/1000000)⟩, ⟨679, true, (100507/1000000)⟩, ⟨789, true, (144901/1000000)⟩, ⟨349, false, (483263/1000000)⟩, ⟨249, false, (95367/125000)⟩, ⟨239, true, (118197/200000)⟩, ⟨178, true, (226067/1000000)⟩, ⟨167, true, (50951/500000)⟩, ⟨267, true, (279931/1000000)⟩, ⟨179, true, (49053/500000)⟩, ⟨279, false, (26937/250000)⟩, ⟨247, false, (97249/200000)⟩, ⟨237, true, (51601/125000)⟩, ⟨569, true, (199893/1000000)⟩, ⟨456, true, (5913/50000)⟩, ⟨346, true, (61451/500000)⟩, ⟨246, true, (58047/500000)⟩, ⟨38, true, (32083/250000)⟩, ⟨237, false, (27609/62500)⟩, ⟨179, false, (11729187241/100000000000)⟩, ⟨169, false, (322162341607/1000000000000)⟩, ⟨168, false, (276837450281/1000000000000)⟩, ⟨589, false, (112806329043/250000000000)⟩, ⟨158, false, (349896170767/500000000000)⟩, ⟨236, false, (4965396189/15625000000)⟩, ⟨89, false, (428473/500000)⟩, ⟨58, false, (428473/500000)⟩, ⟨23, false, (4671925869/31250000000)⟩, ⟨689, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (34114578373/62500000000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (163326293861/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (173738540821/500000000000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 7, 9, 10, 12, 14, 15, 17, 26, 27, 28, 29, 31, 32, 34, 36, 37, 42, 43, 44, 47, 51, 52, 53, 54, 55, 59, 61, 64, 67, 68, 70, 71, 78, 80, 82, 84, 85, 86, 90, 92] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 54, [3, 11, 4, 42, 28, 33, 31], ⟨235, true, (58211/125000)⟩⟩, ⟨.polynomial 55, [36, 12, 35, 0, 20, 43, 31], ⟨589, true, (183867/500000)⟩⟩, ⟨.polynomial 56, [14, 13, 10, 2, 17, 44, 26], ⟨189, true, (105763/250000)⟩⟩, ⟨.polynomial 57, [16, 43, 10, 44, 18, 25, 20], ⟨169, true, (151951/500000)⟩⟩, ⟨.polynomial 57, [17, 44, 11, 45, 19, 26, 30], ⟨247, true, (91737/200000)⟩⟩, ⟨.polynomial 58, [32, 15, 39, 46, 2, 27, 1], ⟨248, false, (333457/1000000)⟩⟩, ⟨.polynomial 59, [18, 46, 14, 47, 31, 0, 23], ⟨189, true, (87381/200000)⟩⟩, ⟨.polynomial 60, [8, 24, 28, 13, 50, 25, 51], ⟨267, false, (176377/500000)⟩⟩]
def state8 : List Endpoint := [⟨267, false, (176377/500000)⟩, ⟨189, true, (87381/200000)⟩, ⟨248, false, (333457/1000000)⟩, ⟨247, true, (91737/200000)⟩, ⟨169, true, (151951/500000)⟩, ⟨189, true, (105763/250000)⟩, ⟨589, true, (183867/500000)⟩, ⟨235, true, (58211/125000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 61, [13, 14, 10, 26, 31, 22, 9], ⟨278, true, (509327/1000000)⟩⟩, ⟨.polynomial 62, [7, 15, 13, 0, 41, 25, 40], ⟨257, true, (5189/40000)⟩⟩, ⟨.polynomial 63, [30, 28, 47, 5, 31, 0, 2], ⟨345, true, (304517/1000000)⟩⟩, ⟨.polynomial 64, [4, 0, 9, 50, 47, 49, 20], ⟨158, true, (177137/250000)⟩⟩]
def state9 : List Endpoint := [⟨158, true, (177137/250000)⟩, ⟨345, true, (304517/1000000)⟩, ⟨257, true, (5189/40000)⟩, ⟨278, true, (509327/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 6)
    (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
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
  have hkept8 := retain_endpoints hstate7 retainChecked8
  have hstate8 := replayWithCorners_sound hs hx hr hkept8 checked8
  have hstate9 := replayWithCorners_sound hs hx hr hstate8 checked9
  exact false_of_endpoints (index := areaIndex (5,1,8))
    (l := 0) (u := 41) (low := (177137/250000)) (high := (349896170767/500000000000))
    hstate9 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage2

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 6)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6))) : False := by
  have hbox := BoundsRmmppp.bounds_hold p hc  hEHQ hAFP hAFQ hAEP hAQS
  have hbox := Stage0.phaseOne_box p hc hbox hEHQ hAFP hAFQ hAEP hAQS hBFP hBQS hCFP
  have hbox := Stage1.phaseOne_box p hc hbox hEHQ hAFP hAFQ hAEP hAQS hBFP hBQS hCFP
  exact Stage2.excluded p hc hbox hEHQ hAFP hAFQ hAEP hAQS hBFP hBQS hCFP

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_SH.Rmmpppmpm
