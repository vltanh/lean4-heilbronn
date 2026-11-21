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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RESHBoundsRmmpmppmp

/-! The scalar contradiction of the RE/SH route BoundsRmmpmppmpm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_SH.BoundsRmmpmppmpm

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

def facts : List SFact := [Bracket.fact (8,9,6) false, Bracket.fact (8,9,7) true, Bracket.fact (6,9,3) true, Bracket.fact (6,2,8) true, Bracket.fact (7,0,4) true, Bracket.fact (1,6,4) true, Bracket.fact (6,0,8) true, Bracket.fact (2,7,5) false, Bracket.fact (5,7,8) true, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,7,9) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (2,7,9) true, Bracket.fact (3,5,6) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 6)
    (hbox : BoundsRmmpmppmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,7,9) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (2,7,9) true :: Bracket.fact (3,5,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) true hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) false hCFP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmppmp.Stage1.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-1703576221/25000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmppmp.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-7489958691/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,3,7) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmppmp.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-32539611799/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,6,9) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmppmp.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-42727380093/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,7,8) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmppmp.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-4514587551/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,4,7) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmppmp.Stage1.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-91372209213/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,1,6) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmppmp.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-2258837841/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,1,7) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,6,9) true) := by
    apply Bracket.fact_intro (2,6,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmppmp.Stage1.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((1953840237/31250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,6,9) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmppmp.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-12615368099/200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmppmp.Stage1.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((83369/1000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmppmp.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((3170396453/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (5,7,8) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  let tb17 := (Bracket.fact (6,9,3) true) :: (Bracket.fact (6,2,8) true) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (1,6,4) true) :: (Bracket.fact (6,0,8) true) :: (Bracket.fact (2,7,5) false) :: tb11
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨3, .hull 5, .central false, .hull 4, false, true⟩, ⟨4, .central false, .hull 3, .hull 4, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨3, .hull 6, .central false, .hull 4, false, true⟩, ⟨2, .hull 4, .central false, .hull 3, false, true⟩]) ht11 (by rfl)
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
  exact ht19

def seeds : List Endpoint := [⟨489, false, (84615086459/125000000000)⟩, ⟨149, false, (258389/500000)⟩, ⟨148, false, (146015246063/200000000000)⟩, ⟨458, false, (47946881959/125000000000)⟩, ⟨145, false, (258389/500000)⟩, ⟨135, false, (174219/200000)⟩, ⟨349, false, (127114151/156250000)⟩, ⟨345, false, (234793/500000)⟩, ⟨129, false, (66441568261/125000000000)⟩, ⟨259, false, (747281/1000000)⟩, ⟨249, false, (438093/500000)⟩, ⟨124, false, (87187853397/100000000000)⟩, ⟨245, false, (1699269837/2500000000)⟩, ⟨59, false, (654288605079/1000000000000)⟩, ⟨49, false, (415568444633/500000000000)⟩, ⟨38, false, (222677999701/500000000000)⟩, ⟨35, false, (174219/200000)⟩, ⟨34, false, (39852218221/50000000000)⟩, ⟨29, false, (138210675591/250000000000)⟩, ⟨28, false, (230923237801/500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (84902106803/125000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (265207/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (241611/500000)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (279/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (241611/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (265207/500000)⟩, ⟨34, true, (157371732667/500000000000)⟩, ⟨29, true, (769442103/7812500000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRmmpmppmp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,8,9) false (84615086459/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmppmp.Stage1.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((84615086459/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (258389/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmppmp.Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((258389/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (146015246063/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmppmp.Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((146015246063/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,8) true (47946881959/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmppmp.Stage1.terminalBox 4 5 8 true
              [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), (1,[]), (1,[3, 10])] ((47946881959/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (258389/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmppmp.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((258389/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (174219/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmppmp.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((174219/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (127114151/156250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmppmp.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((127114151/156250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (234793/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmppmp.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((234793/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (66441568261/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmppmp.Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((66441568261/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (747281/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmppmp.Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((747281/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (438093/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmppmp.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((438093/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (87187853397/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmppmp.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((87187853397/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (1699269837/2500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmppmp.Stage1.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((1699269837/2500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (654288605079/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmppmp.Stage1.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((654288605079/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (415568444633/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmppmp.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((415568444633/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (222677999701/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmppmp.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((222677999701/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (174219/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmppmp.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((174219/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (39852218221/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmppmp.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((39852218221/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (138210675591/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmppmp.Stage1.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((138210675591/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (230923237801/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmppmp.Stage1.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((230923237801/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,2,4) true (84902106803/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmppmp.Stage1.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((84902106803/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (265207/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmppmp.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-265207/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (241611/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmppmp.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-241611/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (241611/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmppmp.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-241611/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (265207/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmppmp.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-265207/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (157371732667/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmppmp.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-157371732667/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,9) true (769442103/7812500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmppmp.Stage1.terminalBox 0 2 9 false
              [(-1,[1, 13]), (1,[0, 1]), (-1,[0, 12])] ((-769442103/7812500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,0,3,4,9⟩
def clause : Clause := [[(-1,[23, 249]), (1,[24, 239]), (-1,[29, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,4,5,6⟩
def clause : Clause := [[(-1,[34, 356]), (-1,[35, 346]), (1,[36, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,0,5,6,8⟩
def clause : Clause := [[(-1,[35, 368]), (1,[36, 358]), (-1,[38, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,4,5,1,6⟩
def clause : Clause := [[(1,[345, 136]), (-1,[134, 356]), (-1,[346, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,0,2,6,9⟩
def clause : Clause := [[(1,[24, 469]), (-1,[46, 249]), (-1,[49, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨4,2,3,8,9⟩
def clause : Clause := [[(-1,[234, 489]), (1,[248, 349]), (-1,[249, 348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(-1,[134, 157]), (-1,[135, 147]), (1,[137, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨9,0,2,4,1⟩
def clause : Clause := [[(-1,[29, 149]), (1,[49, 129]), (-1,[19, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨9,2,4,6,7⟩
def clause : Clause := [[(-1,[249, 679]), (1,[269, 479]), (-1,[279, 469])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 3 5 0 2 4 6
def clause : Clause := [[(-1,[24, 356]), (-1,[246, 35]), (-1,[46, 235]), (1,[26, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 4 1 2 6 7 9
def clause : Clause := [[(1,[267, 149]), (-1,[679, 124]), (-1,[279, 146]), (-1,[269, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 4 6 0 3 5 1
def clause : Clause := [[(1,[35, 146]), (-1,[135, 46]), (-1,[15, 346]), (-1,[13, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(-1,[35, 147]), (1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 4 9 2 3 5 6
def clause : Clause := [[(-1,[235, 469]), (-1,[356, 249]), (1,[256, 349]), (-1,[236, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 5 7 0 2 4 9
def clause : Clause := [[(-1,[24, 579]), (-1,[249, 57]), (1,[49, 257]), (-1,[29, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (-1,[279]), (1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C26

namespace C27
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C27

namespace C28
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C28

namespace C29
def terms : SignedPoly := earSupportTerms (2,0,1,9,4) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C29

namespace C30
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.fan (2,6,9) 7
def clause : Clause := [[(1,[269]), (-1,[267]), (-1,[679]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.fan (4,8,9) 6
def clause : Clause := [[(1,[489]), (-1,[468]), (-1,[689]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.plucker ⟨2,0,3,4,8⟩
def clause : Clause := [[(-1,[23, 248]), (-1,[24, 238]), (1,[28, 234])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.plucker ⟨3,0,2,5,1⟩
def clause : Clause := [[(-1,[23, 135]), (1,[35, 123]), (-1,[13, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.plucker ⟨3,5,1,6,8⟩
def clause : Clause := [[(-1,[135, 368]), (-1,[356, 138]), (1,[358, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [[(-1,[13, 145]), (1,[14, 135]), (-1,[15, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.plucker ⟨7,0,3,5,1⟩
def clause : Clause := [[(-1,[37, 157]), (-1,[57, 137]), (1,[17, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 0 7 3 4 5 1
def clause : Clause := [[(-1,[345, 17]), (-1,[145, 37]), (1,[135, 47]), (-1,[134, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 4 1 2 3 5 6
def clause : Clause := [[(-1,[235, 146]), (-1,[356, 124]), (1,[256, 134]), (-1,[236, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.supportPent (0,3,8,6,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C45

namespace C46
def rel : Relation := Relation.fan (4,7,8) 6
def clause : Clause := [[(1,[478]), (-1,[467]), (-1,[678]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.plucker ⟨3,0,5,1,8⟩
def clause : Clause := [[(1,[35, 138]), (-1,[13, 358]), (-1,[38, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.plucker ⟨3,2,5,1,6⟩
def clause : Clause := [[(1,[235, 136]), (-1,[123, 356]), (-1,[236, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.plucker ⟨4,2,3,7,8⟩
def clause : Clause := [[(-1,[234, 478]), (-1,[247, 348]), (1,[248, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨6,3,4,5,1⟩
def clause : Clause := [[(-1,[346, 156]), (-1,[356, 146]), (1,[136, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (3,4,5,6)
def clause : Clause := [[(1,[345]), (-1,[356]), (-1,[346]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C52

namespace C53
def rel : Relation := Relation.fan (3,4,5) 6
def clause : Clause := [[(1,[345]), (-1,[346]), (-1,[456]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.six 7 9 0 2 4 1
def clause : Clause := [[(-1,[24, 179]), (1,[124, 79]), (-1,[14, 279]), (-1,[12, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.six 1 7 0 2 4 9
def clause : Clause := [[(-1,[24, 179]), (-1,[249, 17]), (1,[49, 127]), (-1,[29, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨6,0,2,1,9⟩
def clause : Clause := [[(-1,[26, 169]), (-1,[16, 269]), (1,[69, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.six 6 8 0 3 4 7
def clause : Clause := [[(-1,[34, 678]), (1,[347, 68]), (-1,[47, 368]), (-1,[37, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    signed_clause hs C26.terms (by simpa [C26.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C27.terms (by
      have h := p.upper_area.1
      norm_num [C27.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C28.terms (by
      have h := p.upper_area.2
      norm_num [C28.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 2 0 1 9 4 false (38/125) (38/125) (66/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,0,1) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,0,1) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,1,9) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,9,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,9,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,3,8,6,7) true (by decide +kernel) (by decide +kernel),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    signed_clause hs C52.terms (by simpa [C52.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [21, 64, 52], ⟨26, false, (493217/1000000)⟩⟩, ⟨.polynomial 1, [18, 65, 46], ⟨36, false, (122209/200000)⟩⟩, ⟨.polynomial 2, [12, 54, 31], ⟨269, false, (345093/500000)⟩⟩, ⟨.polynomial 3, [74, 65, 72, 69, 23], ⟨13, true, (54547/500000)⟩⟩, ⟨.polynomial 4, [75, 55, 72, 61, 25], ⟨239, true, (108509/1000000)⟩⟩, ⟨.polynomial 5, [75, 55, 74, 56, 16], ⟨29, true, (51893/500000)⟩⟩, ⟨.polynomial 6, [77, 46, 72, 60, 21], ⟨235, true, (65091/500000)⟩⟩, ⟨.polynomial 7, [74, 48, 73, 52, 14], ⟨36, true, (8369/50000)⟩⟩]
def state0 : List Endpoint := [⟨36, true, (8369/50000)⟩, ⟨235, true, (65091/500000)⟩, ⟨29, true, (51893/500000)⟩, ⟨239, true, (108509/1000000)⟩, ⟨13, true, (54547/500000)⟩, ⟨269, false, (345093/500000)⟩, ⟨36, false, (122209/200000)⟩, ⟨26, false, (493217/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [74, 46, 73, 49, 6], ⟨358, true, (47441/500000)⟩⟩, ⟨.polynomial 9, [55, 50, 54, 51, 16], ⟨136, true, (200747/1000000)⟩⟩, ⟨.polynomial 10, [74, 61, 73, 62, 31], ⟨469, true, (5329/40000)⟩⟩, ⟨.polynomial 11, [68, 39, 62, 54, 17], ⟨248, true, (111229/1000000)⟩⟩, ⟨.polynomial 12, [58, 39, 54, 44, 16], ⟨137, true, (36483/200000)⟩⟩, ⟨.polynomial 13, [7, 44, 72, 64, 27], ⟨129, true, (56247/500000)⟩⟩, ⟨.polynomial 14, [65, 37, 62, 3, 11], ⟨479, true, (22293/200000)⟩⟩, ⟨.polynomial 15, [85, 56, 67, 81, 79, 8, 22], ⟨26, true, (186083/1000000)⟩⟩]
def state1 : List Endpoint := [⟨26, true, (186083/1000000)⟩, ⟨479, true, (22293/200000)⟩, ⟨129, true, (56247/500000)⟩, ⟨137, true, (36483/200000)⟩, ⟨248, true, (111229/1000000)⟩, ⟨469, true, (5329/40000)⟩, ⟨136, true, (200747/1000000)⟩, ⟨358, true, (47441/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [39, 69, 64, 49, 65, 48, 17], ⟨267, true, (76953/500000)⟩⟩, ⟨.polynomial 17, [59, 81, 79, 62, 13, 53, 33], ⟨146, true, (98061/1000000)⟩⟩, ⟨.polynomial 18, [84, 50, 80, 62, 14, 53, 23], ⟨47, true, (31527/200000)⟩⟩, ⟨.polynomial 19, [12, 8, 60, 70, 74, 53, 25], ⟨256, true, (22257/200000)⟩⟩, ⟨.polynomial 20, [90, 46, 71, 81, 14, 55, 34], ⟨257, true, (60243/500000)⟩⟩, ⟨.polynomial 21, [5, 85, 73], ⟨24, true, (372083/1000000)⟩⟩, ⟨.polynomial 22, [14, 86, 67], ⟨34, true, (17669/50000)⟩⟩, ⟨.polynomial 23, [4, 81, 8], ⟨49, true, (3621/10000)⟩⟩]
def state2 : List Endpoint := [⟨49, true, (3621/10000)⟩, ⟨34, true, (17669/50000)⟩, ⟨24, true, (372083/1000000)⟩, ⟨257, true, (60243/500000)⟩, ⟨256, true, (22257/200000)⟩, ⟨47, true, (31527/200000)⟩, ⟨146, true, (98061/1000000)⟩, ⟨267, true, (76953/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [76, 4, 60], ⟨245, true, (59457/200000)⟩⟩, ⟨.polynomial 25, [8, 73, 48], ⟨269, true, (169953/500000)⟩⟩, ⟨.polynomial 26, [88], ⟨13, true, (279/1000)⟩⟩, ⟨.polynomial 27, [64], ⟨134, false, (721/1000)⟩⟩, ⟨.polynomial 28, [75], ⟨135, false, (721/1000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,9, false⟩, [50, 81, 93, 13, 47, 43], ⟨69, false, (679231/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [51, 82, 94, 14, 24, 40], ⟨269, false, (622037/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [52, 83, 95, 15, 4, 87, 3], ⟨136, false, (472623/1000000)⟩⟩]
def state3 : List Endpoint := [⟨136, false, (472623/1000000)⟩, ⟨269, false, (622037/1000000)⟩, ⟨69, false, (679231/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨269, true, (169953/500000)⟩, ⟨245, true, (59457/200000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [53, 84, 96, 16, 8, 83], ⟨469, true, (144603/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [50, 78, 97, 25, 93, 20, 65], ⟨167, true, (103433/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,3, false⟩, [47, 60, 92, 95, 105, 27, 29], ⟨237, true, (100489/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [48, 61, 93, 96, 13, 10, 86], ⟨247, true, (72861/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [49, 62, 94, 97, 20, 16, 10], ⟨267, true, (38603/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [50, 63, 95, 98, 101, 73, 4], ⟨467, true, (50167/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [50, 74, 18, 90, 92, 81, 29], ⟨368, true, (93257/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 1,9, false⟩, [49, 6, 13, 91, 47, 40], ⟨169, false, (469391/1000000)⟩⟩]
def state4 : List Endpoint := [⟨169, false, (469391/1000000)⟩, ⟨368, true, (93257/1000000)⟩, ⟨467, true, (50167/500000)⟩, ⟨267, true, (38603/250000)⟩, ⟨247, true, (72861/200000)⟩, ⟨237, true, (100489/1000000)⟩, ⟨167, true, (103433/1000000)⟩, ⟨469, true, (144603/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(2,5,9), 7, 0,1, true⟩, [49, 66, 88, 19, 109, 102, 99], ⟨17, true, (116147/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,2, true⟩, [10, 64, 89, 4, 40, 59], ⟨27, false, (230637/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,4, true⟩, [11, 65, 90, 5, 20, 106, 56], ⟨47, false, (513079/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,6, true⟩, [12, 66, 91, 6, 27, 13], ⟨67, false, (112077/250000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,5, false⟩, [13, 67, 92, 7, 19, 80, 78], ⟨457, true, (61771/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,9, false⟩, [14, 68, 93, 8, 96, 12], ⟨479, true, (62689/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [53, 82, 87, 91, 11, 10, 25], ⟨267, true, (156697/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [51, 74, 79, 2, 24, 113, 20], ⟨37, true, (33763/100000)⟩⟩]
def state5 : List Endpoint := [⟨37, true, (33763/100000)⟩, ⟨267, true, (156697/1000000)⟩, ⟨479, true, (62689/500000)⟩, ⟨457, true, (61771/500000)⟩, ⟨67, false, (112077/250000)⟩, ⟨47, false, (513079/1000000)⟩, ⟨27, false, (230637/500000)⟩, ⟨17, true, (116147/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨37, true, (33763/100000)⟩, ⟨267, true, (156697/1000000)⟩, ⟨479, true, (62689/500000)⟩, ⟨457, true, (61771/500000)⟩, ⟨67, false, (112077/250000)⟩, ⟨47, false, (513079/1000000)⟩, ⟨27, false, (230637/500000)⟩, ⟨17, true, (116147/1000000)⟩, ⟨169, false, (469391/1000000)⟩, ⟨368, true, (93257/1000000)⟩, ⟨467, true, (50167/500000)⟩, ⟨167, true, (103433/1000000)⟩, ⟨469, true, (144603/1000000)⟩, ⟨136, false, (472623/1000000)⟩, ⟨269, false, (622037/1000000)⟩, ⟨69, false, (679231/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨34, true, (17669/50000)⟩, ⟨24, true, (372083/1000000)⟩, ⟨47, true, (31527/200000)⟩, ⟨146, true, (98061/1000000)⟩, ⟨129, true, (56247/500000)⟩, ⟨137, true, (36483/200000)⟩, ⟨248, true, (111229/1000000)⟩, ⟨136, true, (200747/1000000)⟩, ⟨358, true, (47441/500000)⟩, ⟨235, true, (65091/500000)⟩, ⟨239, true, (108509/1000000)⟩, ⟨26, false, (493217/1000000)⟩, ⟨489, false, (84615086459/125000000000)⟩, ⟨149, false, (258389/500000)⟩, ⟨148, false, (146015246063/200000000000)⟩, ⟨458, false, (47946881959/125000000000)⟩, ⟨145, false, (258389/500000)⟩, ⟨349, false, (127114151/156250000)⟩, ⟨345, false, (234793/500000)⟩, ⟨129, false, (66441568261/125000000000)⟩, ⟨259, false, (747281/1000000)⟩, ⟨249, false, (438093/500000)⟩, ⟨124, false, (87187853397/100000000000)⟩, ⟨245, false, (1699269837/2500000000)⟩, ⟨59, false, (654288605079/1000000000000)⟩, ⟨49, false, (415568444633/500000000000)⟩, ⟨38, false, (222677999701/500000000000)⟩, ⟨35, false, (174219/200000)⟩, ⟨34, false, (39852218221/50000000000)⟩, ⟨29, false, (138210675591/250000000000)⟩, ⟨28, false, (230923237801/500000000000)⟩, ⟨24, false, (84902106803/125000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (265207/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (241611/500000)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (241611/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (265207/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 15, 16, 17, 18, 19, 20, 21, 25, 26, 29, 30, 34, 35, 36, 38, 39, 41, 43, 47, 48, 49, 50, 51, 52, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 78, 80, 82, 84, 85, 87, 89, 90, 91, 93, 94, 95, 96, 99, 100, 101, 102, 105, 106, 107, 109, 112, 113, 114, 117, 119] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,5, true⟩, [35, 56, 58, 3, 68, 16], ⟨357, false, (411287/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 4,8, false⟩, [36, 57, 59, 4, 35, 34], ⟨478, false, (107267/200000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 0,3, false⟩, [0, 55, 59, 12, 21, 2, 81], ⟨36, true, (22571/125000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 6, 2,3, false⟩, [34, 54, 15, 60, 77, 76, 32], ⟨236, true, (9513/100000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [12, 56, 58, 15, 65, 64, 63], ⟨457, true, (32463/250000)⟩⟩, ⟨.polynomial 29, [25, 45], ⟨29, true, (3733/31250)⟩⟩, ⟨.polynomial 1, [3, 84, 72], ⟨34, true, (45821/125000)⟩⟩, ⟨.polynomial 30, [28, 82, 9], ⟨49, true, (376013/1000000)⟩⟩]
def state6 : List Endpoint := [⟨49, true, (376013/1000000)⟩, ⟨34, true, (45821/125000)⟩, ⟨29, true, (3733/31250)⟩, ⟨457, true, (32463/250000)⟩, ⟨236, true, (9513/100000)⟩, ⟨36, true, (22571/125000)⟩, ⟨478, false, (107267/200000)⟩, ⟨357, false, (411287/1000000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 31, [85, 15, 64], ⟨15, true, (302147/1000000)⟩⟩, ⟨.polynomial 32, [10, 78, 61], ⟨269, true, (342697/1000000)⟩⟩, ⟨.polynomial 33, [5, 68, 66], ⟨145, true, (78963/250000)⟩⟩, ⟨.polynomial 34, [69, 13, 65], ⟨149, true, (155689/500000)⟩⟩, ⟨.polynomial 35, [69, 24, 63], ⟨489, true, (330603/1000000)⟩⟩, ⟨.polynomial 36, [95, 38, 33, 86, 62], ⟨234, true, (48661/500000)⟩⟩, ⟨.polynomial 4, [96, 84, 8, 0, 64], ⟨239, true, (5607/50000)⟩⟩, ⟨.polynomial 5, [35, 38, 96, 85, 56], ⟨29, true, (61017/500000)⟩⟩]
def state7 : List Endpoint := [⟨29, true, (61017/500000)⟩, ⟨239, true, (5607/50000)⟩, ⟨234, true, (48661/500000)⟩, ⟨489, true, (330603/1000000)⟩, ⟨149, true, (155689/500000)⟩, ⟨145, true, (78963/250000)⟩, ⟨269, true, (342697/1000000)⟩, ⟨15, true, (302147/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 37, [98, 80, 34, 44, 62], ⟨123, true, (98323/1000000)⟩⟩, ⟨.polynomial 6, [99, 44, 97, 90, 62], ⟨235, true, (5223/40000)⟩⟩, ⟨.polynomial 38, [82, 27, 81, 80, 31], ⟨358, true, (1537/12500)⟩⟩, ⟨.polynomial 10, [97, 89, 11, 90, 69], ⟨469, true, (36627/250000)⟩⟩, ⟨.polynomial 11, [6, 7, 90, 85, 56], ⟨248, true, (23777/200000)⟩⟩, ⟨.polynomial 39, [39, 10, 12, 88, 37], ⟨14, true, (12989/40000)⟩⟩, ⟨.polynomial 40, [22, 78, 99, 46, 21], ⟨17, true, (14699/125000)⟩⟩, ⟨.polynomial 13, [7, 11, 99, 93, 67], ⟨129, true, (61687/500000)⟩⟩]
def state8 : List Endpoint := [⟨129, true, (61687/500000)⟩, ⟨17, true, (14699/125000)⟩, ⟨14, true, (12989/40000)⟩, ⟨248, true, (23777/200000)⟩, ⟨469, true, (36627/250000)⟩, ⟨358, true, (1537/12500)⟩, ⟨235, true, (5223/40000)⟩, ⟨123, true, (98323/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 14, [94, 76, 93, 4, 38], ⟨479, true, (125663/1000000)⟩⟩, ⟨.polynomial 41, [93, 2, 14, 25, 92, 102, 41], ⟨47, true, (12787/50000)⟩⟩, ⟨.polynomial 15, [46, 89, 97, 106, 104, 8, 63], ⟨26, true, (51149/250000)⟩⟩, ⟨.polynomial 42, [9, 49, 90, 99, 23, 16, 44], ⟨256, true, (60881/500000)⟩⟩, ⟨.polynomial 16, [80, 100, 97, 50, 18, 86, 60], ⟨267, true, (4157/25000)⟩⟩, ⟨.polynomial 17, [93, 107, 20, 95, 47, 89, 75], ⟨146, true, (7417/62500)⟩⟩, ⟨.polynomial 20, [50, 85, 100, 107, 14, 25, 74], ⟨257, true, (27671/200000)⟩⟩, ⟨.polynomial 21, [4, 109, 102], ⟨24, true, (97649/250000)⟩⟩]
def state9 : List Endpoint := [⟨24, true, (97649/250000)⟩, ⟨257, true, (27671/200000)⟩, ⟨146, true, (7417/62500)⟩, ⟨267, true, (4157/25000)⟩, ⟨256, true, (60881/500000)⟩, ⟨26, true, (51149/250000)⟩, ⟨47, true, (12787/50000)⟩, ⟨479, true, (125663/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨24, true, (97649/250000)⟩, ⟨257, true, (27671/200000)⟩, ⟨146, true, (7417/62500)⟩, ⟨267, true, (4157/25000)⟩, ⟨256, true, (60881/500000)⟩, ⟨26, true, (51149/250000)⟩, ⟨47, true, (12787/50000)⟩, ⟨479, true, (125663/1000000)⟩, ⟨129, true, (61687/500000)⟩, ⟨17, true, (14699/125000)⟩, ⟨14, true, (12989/40000)⟩, ⟨248, true, (23777/200000)⟩, ⟨358, true, (1537/12500)⟩, ⟨235, true, (5223/40000)⟩, ⟨123, true, (98323/1000000)⟩, ⟨29, true, (61017/500000)⟩, ⟨239, true, (5607/50000)⟩, ⟨234, true, (48661/500000)⟩, ⟨145, true, (78963/250000)⟩, ⟨34, true, (45821/125000)⟩, ⟨457, true, (32463/250000)⟩, ⟨478, false, (107267/200000)⟩, ⟨357, false, (411287/1000000)⟩, ⟨37, true, (33763/100000)⟩, ⟨67, false, (112077/250000)⟩, ⟨47, false, (513079/1000000)⟩, ⟨27, false, (230637/500000)⟩, ⟨69, false, (679231/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨137, true, (36483/200000)⟩, ⟨136, true, (200747/1000000)⟩, ⟨26, false, (493217/1000000)⟩, ⟨489, false, (84615086459/125000000000)⟩, ⟨149, false, (258389/500000)⟩, ⟨145, false, (258389/500000)⟩, ⟨345, false, (234793/500000)⟩, ⟨129, false, (66441568261/125000000000)⟩, ⟨259, false, (747281/1000000)⟩, ⟨249, false, (438093/500000)⟩, ⟨124, false, (87187853397/100000000000)⟩, ⟨245, false, (1699269837/2500000000)⟩, ⟨59, false, (654288605079/1000000000000)⟩, ⟨49, false, (415568444633/500000000000)⟩, ⟨35, false, (174219/200000)⟩, ⟨34, false, (39852218221/50000000000)⟩, ⟨29, false, (138210675591/250000000000)⟩, ⟨28, false, (230923237801/500000000000)⟩, ⟨24, false, (84902106803/125000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (265207/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (241611/500000)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (241611/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (265207/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 21, 25, 27, 30, 31, 32, 36, 37, 38, 47, 48, 56, 58, 62, 63, 64, 67, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 112, 113, 114] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.polynomial 23, [6, 69, 7], ⟨49, true, (474403/1000000)⟩⟩, ⟨.polynomial 43, [72, 10, 54], ⟨15, true, (37949/125000)⟩⟩, ⟨.polynomial 24, [68, 6, 59], ⟨245, true, (153881/500000)⟩⟩, ⟨.polynomial 44, [41, 67, 10], ⟨247, false, (657523/1000000)⟩⟩, ⟨.polynomial 25, [7, 68, 53], ⟨269, true, (8807/25000)⟩⟩, ⟨.polynomial 45, [28, 29], ⟨36, true, (18967/100000)⟩⟩, ⟨.polynomial 26, [4], ⟨13, true, (37949/125000)⟩⟩, ⟨.polynomial 27, [25], ⟨134, false, (171037/250000)⟩⟩]
def state10 : List Endpoint := [⟨134, false, (171037/250000)⟩, ⟨13, true, (37949/125000)⟩, ⟨36, true, (18967/100000)⟩, ⟨269, true, (8807/25000)⟩, ⟨247, false, (657523/1000000)⟩, ⟨245, true, (153881/500000)⟩, ⟨15, true, (37949/125000)⟩, ⟨49, true, (474403/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [55, 74, 80, 13, 23, 46], ⟨269, false, (309769/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [56, 75, 81, 14, 2, 23, 1], ⟨136, false, (441767/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [57, 76, 82, 15, 9, 75], ⟨469, true, (7999/50000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [55, 72, 83, 5, 9, 70, 29], ⟨156, true, (13319/40000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [56, 73, 84, 6, 21, 41, 67], ⟨167, true, (53151/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [54, 65, 82, 84, 13, 10, 78], ⟨247, true, (74887/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [55, 66, 83, 85, 19, 18, 9], ⟨267, true, (166301/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [56, 67, 84, 86, 87, 72, 4], ⟨467, true, (2563/25000)⟩⟩]
def state11 : List Endpoint := [⟨467, true, (2563/25000)⟩, ⟨267, true, (166301/1000000)⟩, ⟨247, true, (74887/200000)⟩, ⟨167, true, (53151/500000)⟩, ⟨156, true, (13319/40000)⟩, ⟨469, true, (7999/50000)⟩, ⟨136, false, (441767/1000000)⟩, ⟨269, false, (309769/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [56, 73, 20, 82, 84, 76, 28], ⟨368, true, (97099/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,7, false⟩, [13, 1, 2, 83, 43, 42], ⟨67, false, (27027/62500)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 1,9, false⟩, [56, 7, 13, 84, 54, 51], ⟨169, false, (469183/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 0,1, true⟩, [56, 71, 83, 20, 94, 17, 89], ⟨17, true, (14901/125000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,2, true⟩, [11, 69, 84, 5, 51, 65], ⟨27, false, (57613/125000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,4, true⟩, [12, 70, 85, 6, 21, 93, 63], ⟨47, false, (509017/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,9, false⟩, [13, 71, 86, 7, 87, 11], ⟨479, true, (2003/15625)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [58, 80, 81, 84, 16, 33, 21], ⟨16, true, (307777/1000000)⟩⟩]
def state12 : List Endpoint := [⟨16, true, (307777/1000000)⟩, ⟨479, true, (2003/15625)⟩, ⟨47, false, (509017/1000000)⟩, ⟨27, false, (57613/125000)⟩, ⟨17, true, (14901/125000)⟩, ⟨169, false, (469183/1000000)⟩, ⟨67, false, (27027/62500)⟩, ⟨368, true, (97099/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [58, 77, 79, 44, 43, 98, 17], ⟨37, true, (11117/31250)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [59, 78, 80, 45, 60, 17], ⟨347, false, (32651/62500)⟩⟩, ⟨.barycentric ⟨(4,9,8), 6, 2,3, false⟩, [58, 74, 15, 80, 43, 94, 42], ⟨236, true, (96223/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [8, 76, 78, 14, 45, 84, 83], ⟨457, true, (137173/1000000)⟩⟩, ⟨.polynomial 1, [22, 100, 89], ⟨34, true, (37567/100000)⟩⟩, ⟨.polynomial 30, [35, 98, 6], ⟨49, true, (119233/250000)⟩⟩, ⟨.polynomial 31, [101, 10, 83], ⟨15, true, (38151/125000)⟩⟩, ⟨.polynomial 32, [16, 95, 80], ⟨269, true, (352301/1000000)⟩⟩]
def state13 : List Endpoint := [⟨269, true, (352301/1000000)⟩, ⟨15, true, (38151/125000)⟩, ⟨49, true, (119233/250000)⟩, ⟨34, true, (37567/100000)⟩, ⟨457, true, (137173/1000000)⟩, ⟨236, true, (96223/1000000)⟩, ⟨347, false, (32651/62500)⟩, ⟨37, true, (11117/31250)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨269, true, (352301/1000000)⟩, ⟨15, true, (38151/125000)⟩, ⟨49, true, (119233/250000)⟩, ⟨34, true, (37567/100000)⟩, ⟨457, true, (137173/1000000)⟩, ⟨236, true, (96223/1000000)⟩, ⟨347, false, (32651/62500)⟩, ⟨37, true, (11117/31250)⟩, ⟨16, true, (307777/1000000)⟩, ⟨479, true, (2003/15625)⟩, ⟨47, false, (509017/1000000)⟩, ⟨27, false, (57613/125000)⟩, ⟨67, false, (27027/62500)⟩, ⟨368, true, (97099/1000000)⟩, ⟨467, true, (2563/25000)⟩, ⟨247, true, (74887/200000)⟩, ⟨156, true, (13319/40000)⟩, ⟨136, false, (441767/1000000)⟩, ⟨269, false, (309769/500000)⟩, ⟨134, false, (171037/250000)⟩, ⟨13, true, (37949/125000)⟩, ⟨24, true, (97649/250000)⟩, ⟨146, true, (7417/62500)⟩, ⟨129, true, (61687/500000)⟩, ⟨248, true, (23777/200000)⟩, ⟨358, true, (1537/12500)⟩, ⟨235, true, (5223/40000)⟩, ⟨478, false, (107267/200000)⟩, ⟨357, false, (411287/1000000)⟩, ⟨69, false, (679231/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨137, true, (36483/200000)⟩, ⟨136, true, (200747/1000000)⟩, ⟨26, false, (493217/1000000)⟩, ⟨149, false, (258389/500000)⟩, ⟨145, false, (258389/500000)⟩, ⟨345, false, (234793/500000)⟩, ⟨129, false, (66441568261/125000000000)⟩, ⟨249, false, (438093/500000)⟩, ⟨124, false, (87187853397/100000000000)⟩, ⟨245, false, (1699269837/2500000000)⟩, ⟨59, false, (654288605079/1000000000000)⟩, ⟨49, false, (415568444633/500000000000)⟩, ⟨35, false, (174219/200000)⟩, ⟨34, false, (39852218221/50000000000)⟩, ⟨29, false, (138210675591/250000000000)⟩, ⟨28, false, (230923237801/500000000000)⟩, ⟨24, false, (84902106803/125000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (265207/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (241611/500000)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (241611/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (265207/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 18, 20, 22, 23, 24, 25, 32, 34, 40, 43, 44, 45, 53, 54, 59, 60, 61, 62, 63, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 33, [4, 54, 52], ⟨145, true, (323173/1000000)⟩⟩, ⟨.polynomial 34, [55, 10, 51], ⟨149, true, (19637/62500)⟩⟩, ⟨.polynomial 46, [16, 55, 51], ⟨478, true, (7213/25000)⟩⟩, ⟨.polynomial 36, [77, 27, 24, 69, 49], ⟨234, true, (102591/1000000)⟩⟩, ⟨.polynomial 5, [25, 27, 77, 67, 43], ⟨29, true, (129297/1000000)⟩⟩, ⟨.polynomial 37, [79, 62, 25, 31, 48], ⟨123, true, (20427/200000)⟩⟩, ⟨.polynomial 47, [26, 31, 77, 63, 49], ⟨138, true, (99481/1000000)⟩⟩, ⟨.polynomial 48, [1, 63, 12, 64, 24], ⟨235, true, (17129/125000)⟩⟩]
def state14 : List Endpoint := [⟨235, true, (17129/125000)⟩, ⟨138, true, (99481/1000000)⟩, ⟨123, true, (20427/200000)⟩, ⟨29, true, (129297/1000000)⟩, ⟨234, true, (102591/1000000)⟩, ⟨478, true, (7213/25000)⟩, ⟨149, true, (19637/62500)⟩, ⟨145, true, (323173/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 38, [65, 21, 64, 1, 25], ⟨358, true, (5501/40000)⟩⟩, ⟨.polynomial 10, [79, 72, 11, 73, 56], ⟨469, true, (80163/500000)⟩⟩, ⟨.polynomial 49, [6, 7, 25, 68, 16], ⟨248, true, (24663/200000)⟩⟩, ⟨.polynomial 39, [31, 10, 12, 71, 41], ⟨14, true, (42579/125000)⟩⟩, ⟨.polynomial 50, [71, 28, 68, 34, 29], ⟨456, true, (95079/1000000)⟩⟩, ⟨.polynomial 40, [20, 65, 82, 44, 41], ⟨17, true, (15211/125000)⟩⟩, ⟨.polynomial 13, [9, 12, 82, 77, 56], ⟨129, true, (31633/250000)⟩⟩, ⟨.polynomial 14, [78, 63, 77, 5, 33], ⟨479, true, (32061/250000)⟩⟩]
def state15 : List Endpoint := [⟨479, true, (32061/250000)⟩, ⟨129, true, (31633/250000)⟩, ⟨17, true, (15211/125000)⟩, ⟨456, true, (95079/1000000)⟩, ⟨14, true, (42579/125000)⟩, ⟨248, true, (24663/200000)⟩, ⟨469, true, (80163/500000)⟩, ⟨358, true, (5501/40000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 41, [77, 2, 15, 23, 76, 85, 46], ⟨47, true, (268873/1000000)⟩⟩, ⟨.polynomial 15, [38, 73, 81, 89, 87, 9, 53], ⟨26, true, (209541/1000000)⟩⟩, ⟨.polynomial 42, [10, 40, 74, 83, 23, 17, 37], ⟨256, true, (134909/1000000)⟩⟩, ⟨.polynomial 16, [67, 84, 81, 41, 19, 73, 53], ⟨267, true, (85859/500000)⟩⟩, ⟨.polynomial 17, [77, 90, 21, 79, 40, 7, 63], ⟨146, true, (122349/1000000)⟩⟩, ⟨.polynomial 21, [3, 91, 85], ⟨24, true, (395541/1000000)⟩⟩, ⟨.polynomial 23, [5, 89, 6], ⟨49, true, (490117/1000000)⟩⟩, ⟨.polynomial 43, [92, 9, 75], ⟨15, true, (38461/125000)⟩⟩]
def state16 : List Endpoint := [⟨15, true, (38461/125000)⟩, ⟨49, true, (490117/1000000)⟩, ⟨24, true, (395541/1000000)⟩, ⟨146, true, (122349/1000000)⟩, ⟨267, true, (85859/500000)⟩, ⟨256, true, (134909/1000000)⟩, ⟨26, true, (209541/1000000)⟩, ⟨47, true, (268873/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 24, [88, 5, 11], ⟨245, true, (80747/250000)⟩⟩, ⟨.polynomial 44, [63, 87, 9], ⟨247, false, (327471/500000)⟩⟩, ⟨.polynomial 25, [6, 88, 74], ⟨269, true, (178859/500000)⟩⟩, ⟨.polynomial 51, [86, 83, 14], ⟨345, true, (281079/1000000)⟩⟩, ⟨.polynomial 45, [35, 40], ⟨36, true, (205367/1000000)⟩⟩, ⟨.polynomial 52, [25], ⟨123, true, (102591/1000000)⟩⟩, ⟨.polynomial 26, [6], ⟨13, true, (38461/125000)⟩⟩, ⟨.polynomial 27, [30], ⟨134, false, (676827/1000000)⟩⟩]
def state17 : List Endpoint := [⟨134, false, (676827/1000000)⟩, ⟨13, true, (38461/125000)⟩, ⟨123, true, (102591/1000000)⟩, ⟨36, true, (205367/1000000)⟩, ⟨345, true, (281079/1000000)⟩, ⟨269, true, (178859/500000)⟩, ⟨247, false, (327471/500000)⟩, ⟨245, true, (80747/250000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨134, false, (676827/1000000)⟩, ⟨13, true, (38461/125000)⟩, ⟨123, true, (102591/1000000)⟩, ⟨36, true, (205367/1000000)⟩, ⟨345, true, (281079/1000000)⟩, ⟨269, true, (178859/500000)⟩, ⟨247, false, (327471/500000)⟩, ⟨245, true, (80747/250000)⟩, ⟨15, true, (38461/125000)⟩, ⟨49, true, (490117/1000000)⟩, ⟨24, true, (395541/1000000)⟩, ⟨146, true, (122349/1000000)⟩, ⟨256, true, (134909/1000000)⟩, ⟨26, true, (209541/1000000)⟩, ⟨47, true, (268873/1000000)⟩, ⟨129, true, (31633/250000)⟩, ⟨17, true, (15211/125000)⟩, ⟨456, true, (95079/1000000)⟩, ⟨14, true, (42579/125000)⟩, ⟨248, true, (24663/200000)⟩, ⟨358, true, (5501/40000)⟩, ⟨235, true, (17129/125000)⟩, ⟨29, true, (129297/1000000)⟩, ⟨234, true, (102591/1000000)⟩, ⟨145, true, (323173/1000000)⟩, ⟨34, true, (37567/100000)⟩, ⟨457, true, (137173/1000000)⟩, ⟨16, true, (307777/1000000)⟩, ⟨47, false, (509017/1000000)⟩, ⟨27, false, (57613/125000)⟩, ⟨478, false, (107267/200000)⟩, ⟨69, false, (679231/1000000)⟩, ⟨137, true, (36483/200000)⟩, ⟨136, true, (200747/1000000)⟩, ⟨26, false, (493217/1000000)⟩, ⟨149, false, (258389/500000)⟩, ⟨145, false, (258389/500000)⟩, ⟨345, false, (234793/500000)⟩, ⟨129, false, (66441568261/125000000000)⟩, ⟨249, false, (438093/500000)⟩, ⟨124, false, (87187853397/100000000000)⟩, ⟨245, false, (1699269837/2500000000)⟩, ⟨59, false, (654288605079/1000000000000)⟩, ⟨49, false, (415568444633/500000000000)⟩, ⟨35, false, (174219/200000)⟩, ⟨34, false, (39852218221/50000000000)⟩, ⟨29, false, (138210675591/250000000000)⟩, ⟨28, false, (230923237801/500000000000)⟩, ⟨24, false, (84902106803/125000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (265207/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (241611/500000)⟩, ⟨279, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (241611/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (265207/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 17, 18, 19, 20, 21, 23, 24, 27, 28, 31, 35, 36, 40, 42, 43, 59, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 28, [4], ⟨135, false, (718921/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [49, 65, 71, 14, 23, 40], ⟨269, false, (38659/62500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [50, 66, 72, 15, 3, 4, 2], ⟨136, false, (217653/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [51, 67, 73, 16, 12, 66], ⟨469, true, (40533/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [49, 64, 74, 7, 12, 62, 28], ⟨156, true, (67533/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [50, 65, 75, 8, 21, 37, 60], ⟨167, true, (5339/50000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [48, 58, 73, 75, 16, 13, 69], ⟨247, true, (77207/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [49, 59, 74, 76, 20, 19, 12], ⟨267, true, (88593/500000)⟩⟩]
def state18 : List Endpoint := [⟨267, true, (88593/500000)⟩, ⟨247, true, (77207/200000)⟩, ⟨167, true, (5339/50000)⟩, ⟨156, true, (67533/200000)⟩, ⟨469, true, (40533/250000)⟩, ⟨136, false, (217653/500000)⟩, ⟨269, false, (38659/62500)⟩, ⟨135, false, (718921/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [50, 60, 75, 77, 78, 25, 4], ⟨467, true, (103121/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [50, 26, 21, 73, 75, 68, 29], ⟨368, true, (24773/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,7, false⟩, [16, 1, 2, 74, 39, 38], ⟨67, false, (429163/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 1,9, false⟩, [50, 7, 16, 75, 49, 46], ⟨169, false, (469091/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,2, true⟩, [10, 61, 74, 4, 46, 58], ⟨27, false, (460757/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,4, true⟩, [11, 62, 75, 5, 23, 83, 56], ⟨47, false, (126939/250000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [12, 63, 76, 6, 87, 41, 82], ⟨17, true, (31323/250000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,9, false⟩, [13, 64, 77, 7, 78, 11], ⟨479, true, (64361/500000)⟩⟩]
def state19 : List Endpoint := [⟨479, true, (64361/500000)⟩, ⟨17, true, (31323/250000)⟩, ⟨47, false, (126939/250000)⟩, ⟨27, false, (460757/1000000)⟩, ⟨169, false, (469091/1000000)⟩, ⟨67, false, (429163/1000000)⟩, ⟨368, true, (24773/250000)⟩, ⟨467, true, (103121/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [53, 33, 73, 76, 17, 34, 24], ⟨16, true, (78553/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, false⟩, [17, 28, 50, 77, 21, 41], ⟨456, true, (5951/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [54, 71, 73, 44, 43, 90, 19], ⟨37, true, (90001/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [55, 72, 74, 45, 42, 40, 21], ⟨237, true, (108789/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [56, 73, 75, 46, 57, 20], ⟨347, false, (51773/100000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 2,3, false⟩, [51, 71, 75, 12, 44, 1, 87], ⟨236, true, (487/5000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [10, 71, 73, 16, 46, 4, 78], ⟨457, true, (2173/15625)⟩⟩, ⟨.polynomial 1, [26, 93, 83], ⟨34, true, (391367/1000000)⟩⟩]
def state20 : List Endpoint := [⟨34, true, (391367/1000000)⟩, ⟨457, true, (2173/15625)⟩, ⟨236, true, (487/5000)⟩, ⟨347, false, (51773/100000)⟩, ⟨237, true, (108789/1000000)⟩, ⟨37, true, (90001/250000)⟩, ⟨456, true, (5951/62500)⟩, ⟨16, true, (78553/250000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 30, [38, 91, 8], ⟨49, true, (98119/200000)⟩⟩, ⟨.polynomial 31, [94, 10, 78], ⟨15, true, (77823/250000)⟩⟩, ⟨.polynomial 32, [18, 88, 75], ⟨269, true, (181593/500000)⟩⟩, ⟨.polynomial 53, [87, 84, 9], ⟨345, true, (4394/15625)⟩⟩, ⟨.polynomial 33, [5, 83, 81], ⟨145, true, (20317/62500)⟩⟩, ⟨.polynomial 34, [84, 13, 80], ⟨149, true, (157361/500000)⟩⟩, ⟨.polynomial 46, [21, 84, 80], ⟨478, true, (289121/1000000)⟩⟩, ⟨.polynomial 36, [105, 50, 41, 97, 78], ⟨234, true, (104479/1000000)⟩⟩]
def state21 : List Endpoint := [⟨234, true, (104479/1000000)⟩, ⟨478, true, (289121/1000000)⟩, ⟨149, true, (157361/500000)⟩, ⟨145, true, (20317/62500)⟩, ⟨345, true, (4394/15625)⟩, ⟨269, true, (181593/500000)⟩, ⟨15, true, (77823/250000)⟩, ⟨49, true, (98119/200000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨234, true, (104479/1000000)⟩, ⟨478, true, (289121/1000000)⟩, ⟨149, true, (157361/500000)⟩, ⟨145, true, (20317/62500)⟩, ⟨345, true, (4394/15625)⟩, ⟨269, true, (181593/500000)⟩, ⟨15, true, (77823/250000)⟩, ⟨49, true, (98119/200000)⟩, ⟨34, true, (391367/1000000)⟩, ⟨457, true, (2173/15625)⟩, ⟨236, true, (487/5000)⟩, ⟨347, false, (51773/100000)⟩, ⟨37, true, (90001/250000)⟩, ⟨16, true, (78553/250000)⟩, ⟨17, true, (31323/250000)⟩, ⟨47, false, (126939/250000)⟩, ⟨27, false, (460757/1000000)⟩, ⟨67, false, (429163/1000000)⟩, ⟨368, true, (24773/250000)⟩, ⟨247, true, (77207/200000)⟩, ⟨156, true, (67533/200000)⟩, ⟨136, false, (217653/500000)⟩, ⟨269, false, (38659/62500)⟩, ⟨135, false, (718921/1000000)⟩, ⟨134, false, (676827/1000000)⟩, ⟨13, true, (38461/125000)⟩, ⟨24, true, (395541/1000000)⟩, ⟨146, true, (122349/1000000)⟩, ⟨129, true, (31633/250000)⟩, ⟨358, true, (5501/40000)⟩, ⟨235, true, (17129/125000)⟩, ⟨478, false, (107267/200000)⟩, ⟨69, false, (679231/1000000)⟩, ⟨137, true, (36483/200000)⟩, ⟨26, false, (493217/1000000)⟩, ⟨149, false, (258389/500000)⟩, ⟨145, false, (258389/500000)⟩, ⟨345, false, (234793/500000)⟩, ⟨129, false, (66441568261/125000000000)⟩, ⟨249, false, (438093/500000)⟩, ⟨124, false, (87187853397/100000000000)⟩, ⟨245, false, (1699269837/2500000000)⟩, ⟨59, false, (654288605079/1000000000000)⟩, ⟨49, false, (415568444633/500000000000)⟩, ⟨35, false, (174219/200000)⟩, ⟨34, false, (39852218221/50000000000)⟩, ⟨29, false, (138210675591/250000000000)⟩, ⟨28, false, (230923237801/500000000000)⟩, ⟨24, false, (84902106803/125000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (265207/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (241611/500000)⟩, ⟨279, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (241611/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (265207/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 18, 19, 21, 22, 25, 27, 29, 30, 31, 32, 33, 42, 43, 47, 52, 53, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 5, [26, 28, 72, 63, 40], ⟨29, true, (131429/1000000)⟩⟩, ⟨.polynomial 37, [74, 59, 26, 31, 45], ⟨123, true, (10503/100000)⟩⟩, ⟨.polynomial 47, [27, 31, 72, 60, 46], ⟨138, true, (26301/250000)⟩⟩, ⟨.polynomial 48, [1, 60, 13, 61, 24], ⟨235, true, (141119/1000000)⟩⟩, ⟨.polynomial 38, [62, 22, 61, 1, 25], ⟨358, true, (71609/500000)⟩⟩, ⟨.polynomial 10, [74, 68, 12, 69, 53], ⟨469, true, (162197/1000000)⟩⟩, ⟨.polynomial 49, [6, 7, 25, 65, 17], ⟨248, true, (15961/125000)⟩⟩, ⟨.polynomial 39, [32, 10, 13, 68, 30], ⟨14, true, (8709/25000)⟩⟩]
def state22 : List Endpoint := [⟨14, true, (8709/25000)⟩, ⟨248, true, (15961/125000)⟩, ⟨469, true, (162197/1000000)⟩, ⟨358, true, (71609/500000)⟩, ⟨235, true, (141119/1000000)⟩, ⟨138, true, (26301/250000)⟩, ⟨123, true, (10503/100000)⟩, ⟨29, true, (131429/1000000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 50, [68, 28, 65, 35, 29], ⟨456, true, (49139/500000)⟩⟩, ⟨.polynomial 13, [8, 11, 76, 72, 52], ⟨129, true, (63711/500000)⟩⟩, ⟨.polynomial 14, [73, 59, 72, 4, 32], ⟨479, true, (128731/1000000)⟩⟩, ⟨.polynomial 41, [15, 25, 14, 23, 72, 79, 34], ⟨47, true, (274301/1000000)⟩⟩, ⟨.polynomial 15, [38, 69, 76, 83, 81, 8, 49], ⟨26, true, (21133/100000)⟩⟩, ⟨.polynomial 42, [9, 40, 70, 78, 23, 16, 37], ⟨256, true, (138687/1000000)⟩⟩, ⟨.polynomial 17, [72, 83, 20, 74, 39, 5, 58], ⟨146, true, (3893/31250)⟩⟩, ⟨.polynomial 54, [41, 66, 7, 77, 87, 4, 55], ⟨79, true, (2327/25000)⟩⟩]
def state23 : List Endpoint := [⟨79, true, (2327/25000)⟩, ⟨146, true, (3893/31250)⟩, ⟨256, true, (138687/1000000)⟩, ⟨26, true, (21133/100000)⟩, ⟨47, true, (274301/1000000)⟩, ⟨479, true, (128731/1000000)⟩, ⟨129, true, (63711/500000)⟩, ⟨456, true, (49139/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 21, [3, 85, 80], ⟨24, true, (39733/100000)⟩⟩, ⟨.polynomial 23, [5, 1, 6], ⟨49, true, (31007/62500)⟩⟩, ⟨.polynomial 24, [82, 4, 9], ⟨245, true, (65993/200000)⟩⟩, ⟨.polynomial 44, [58, 81, 8], ⟨247, false, (130891/200000)⟩⟩, ⟨.polynomial 51, [80, 77, 11], ⟨345, true, (142139/500000)⟩⟩, ⟨.polynomial 45, [33, 38], ⟨36, true, (208977/1000000)⟩⟩, ⟨.polynomial 26, [28], ⟨13, true, (77823/250000)⟩⟩, ⟨.polynomial 27, [26], ⟨134, false, (42183/62500)⟩⟩]
def state24 : List Endpoint := [⟨134, false, (42183/62500)⟩, ⟨13, true, (77823/250000)⟩, ⟨36, true, (208977/1000000)⟩, ⟨345, true, (142139/500000)⟩, ⟨247, false, (130891/200000)⟩, ⟨245, true, (65993/200000)⟩, ⟨49, true, (31007/62500)⟩, ⟨24, true, (39733/100000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 28, [3], ⟨135, false, (357861/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [73, 89, 94, 12, 24, 64], ⟨269, false, (154563/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [74, 90, 95, 13, 3, 24, 2], ⟨136, false, (433099/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [75, 91, 96, 14, 9, 90], ⟨469, true, (20369/125000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [73, 88, 97, 6, 34, 86, 31], ⟨156, true, (42559/125000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [74, 89, 98, 7, 43, 62, 84], ⟨167, true, (67/625)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [72, 82, 14, 98, 13, 11, 93], ⟨247, true, (391283/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [73, 83, 15, 99, 18, 17, 36], ⟨267, true, (90461/500000)⟩⟩]
def state25 : List Endpoint := [⟨267, true, (90461/500000)⟩, ⟨247, true, (391283/1000000)⟩, ⟨167, true, (67/625)⟩, ⟨156, true, (42559/125000)⟩, ⟨469, true, (20369/125000)⟩, ⟨136, false, (433099/1000000)⟩, ⟨269, false, (154563/250000)⟩, ⟨135, false, (357861/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [74, 84, 16, 100, 101, 23, 4], ⟨467, true, (103693/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [74, 24, 19, 97, 99, 92, 28], ⟨368, true, (99871/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,7, false⟩, [14, 1, 2, 98, 50, 49], ⟨67, false, (107039/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 1,9, false⟩, [74, 7, 40, 99, 73, 70], ⟨169, false, (468999/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,2, true⟩, [10, 85, 98, 4, 70, 82], ⟨27, false, (460713/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,4, true⟩, [11, 86, 99, 5, 20, 106, 80], ⟨47, false, (253667/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [12, 87, 100, 6, 110, 51, 105], ⟨17, true, (5051/40000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,9, false⟩, [13, 88, 101, 7, 102, 11], ⟨479, true, (64453/500000)⟩⟩]
def state26 : List Endpoint := [⟨479, true, (64453/500000)⟩, ⟨17, true, (5051/40000)⟩, ⟨47, false, (253667/500000)⟩, ⟨27, false, (460713/1000000)⟩, ⟨169, false, (468999/1000000)⟩, ⟨67, false, (107039/250000)⟩, ⟨368, true, (99871/1000000)⟩, ⟨467, true, (103693/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨479, true, (64453/500000)⟩, ⟨17, true, (5051/40000)⟩, ⟨47, false, (253667/500000)⟩, ⟨27, false, (460713/1000000)⟩, ⟨169, false, (468999/1000000)⟩, ⟨67, false, (107039/250000)⟩, ⟨368, true, (99871/1000000)⟩, ⟨467, true, (103693/1000000)⟩, ⟨267, true, (90461/500000)⟩, ⟨247, true, (391283/1000000)⟩, ⟨167, true, (67/625)⟩, ⟨156, true, (42559/125000)⟩, ⟨136, false, (433099/1000000)⟩, ⟨269, false, (154563/250000)⟩, ⟨135, false, (357861/500000)⟩, ⟨134, false, (42183/62500)⟩, ⟨13, true, (77823/250000)⟩, ⟨36, true, (208977/1000000)⟩, ⟨345, true, (142139/500000)⟩, ⟨24, true, (39733/100000)⟩, ⟨79, true, (2327/25000)⟩, ⟨146, true, (3893/31250)⟩, ⟨47, true, (274301/1000000)⟩, ⟨129, true, (63711/500000)⟩, ⟨456, true, (49139/500000)⟩, ⟨14, true, (8709/25000)⟩, ⟨248, true, (15961/125000)⟩, ⟨358, true, (71609/500000)⟩, ⟨235, true, (141119/1000000)⟩, ⟨123, true, (10503/100000)⟩, ⟨234, true, (104479/1000000)⟩, ⟨145, true, (20317/62500)⟩, ⟨15, true, (77823/250000)⟩, ⟨34, true, (391367/1000000)⟩, ⟨457, true, (2173/15625)⟩, ⟨478, false, (107267/200000)⟩, ⟨69, false, (679231/1000000)⟩, ⟨26, false, (493217/1000000)⟩, ⟨149, false, (258389/500000)⟩, ⟨145, false, (258389/500000)⟩, ⟨345, false, (234793/500000)⟩, ⟨129, false, (66441568261/125000000000)⟩, ⟨249, false, (438093/500000)⟩, ⟨124, false, (87187853397/100000000000)⟩, ⟨245, false, (1699269837/2500000000)⟩, ⟨59, false, (654288605079/1000000000000)⟩, ⟨49, false, (415568444633/500000000000)⟩, ⟨35, false, (174219/200000)⟩, ⟨34, false, (39852218221/50000000000)⟩, ⟨29, false, (138210675591/250000000000)⟩, ⟨28, false, (230923237801/500000000000)⟩, ⟨24, false, (84902106803/125000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (265207/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (241611/500000)⟩, ⟨279, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (241611/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (265207/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 23, 24, 25, 28, 30, 31, 32, 33, 35, 36, 38, 40, 43, 46, 48, 49, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [40, 24, 60, 63, 16, 25, 32], ⟨16, true, (318633/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [40, 57, 59, 35, 34, 75, 17], ⟨37, true, (73027/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [41, 58, 60, 36, 32, 30, 31], ⟨237, true, (111221/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [42, 59, 61, 37, 43, 18], ⟨347, false, (258257/500000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 2,3, false⟩, [39, 57, 61, 11, 34, 1, 73], ⟨236, true, (98149/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [9, 57, 59, 15, 36, 29, 64], ⟨457, true, (28013/200000)⟩⟩, ⟨.polynomial 1, [23, 78, 69], ⟨34, true, (394977/1000000)⟩⟩, ⟨.polynomial 30, [29, 27, 7], ⟨49, true, (496287/1000000)⟩⟩]
def state27 : List Endpoint := [⟨49, true, (496287/1000000)⟩, ⟨34, true, (394977/1000000)⟩, ⟨457, true, (28013/200000)⟩, ⟨236, true, (98149/1000000)⟩, ⟨347, false, (258257/500000)⟩, ⟨237, true, (111221/1000000)⟩, ⟨37, true, (73027/200000)⟩, ⟨16, true, (318633/1000000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 31, [79, 9, 64], ⟨15, true, (12491/40000)⟩⟩, ⟨.polynomial 32, [17, 74, 61], ⟨269, true, (183461/500000)⟩⟩, ⟨.polynomial 33, [4, 68, 66], ⟨145, true, (65213/200000)⟩⟩, ⟨.polynomial 34, [69, 11, 65], ⟨149, true, (157453/500000)⟩⟩, ⟨.polynomial 46, [19, 69, 65], ⟨478, true, (289693/1000000)⟩⟩, ⟨.polynomial 36, [89, 39, 32, 82, 63], ⟨234, true, (2643/25000)⟩⟩, ⟨.polynomial 5, [33, 37, 89, 80, 57], ⟨29, true, (66047/500000)⟩⟩, ⟨.polynomial 37, [91, 76, 31, 43, 62], ⟨123, true, (53529/500000)⟩⟩]
def state28 : List Endpoint := [⟨123, true, (53529/500000)⟩, ⟨29, true, (66047/500000)⟩, ⟨234, true, (2643/25000)⟩, ⟨478, true, (289693/1000000)⟩, ⟨149, true, (157453/500000)⟩, ⟨145, true, (65213/200000)⟩, ⟨269, true, (183461/500000)⟩, ⟨15, true, (12491/40000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 47, [32, 43, 89, 77, 63], ⟨138, true, (3369/31250)⟩⟩, ⟨.polynomial 48, [1, 77, 12, 78, 29], ⟨235, true, (143191/1000000)⟩⟩, ⟨.polynomial 38, [79, 24, 78, 1, 30], ⟨358, true, (145461/1000000)⟩⟩, ⟨.polynomial 10, [91, 85, 11, 86, 70], ⟨469, true, (5093/31250)⟩⟩, ⟨.polynomial 49, [6, 7, 29, 82, 16], ⟨248, true, (64873/500000)⟩⟩, ⟨.polynomial 39, [37, 10, 12, 85, 35], ⟨14, true, (7053/20000)⟩⟩, ⟨.polynomial 50, [85, 33, 82, 43, 34], ⟨456, true, (4993/50000)⟩⟩, ⟨.polynomial 13, [8, 11, 93, 89, 69], ⟨129, true, (127703/1000000)⟩⟩]
def state29 : List Endpoint := [⟨129, true, (127703/1000000)⟩, ⟨456, true, (4993/50000)⟩, ⟨14, true, (7053/20000)⟩, ⟨248, true, (64873/500000)⟩, ⟨469, true, (5093/31250)⟩, ⟨358, true, (145461/1000000)⟩, ⟨235, true, (143191/1000000)⟩, ⟨138, true, (3369/31250)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 14, [90, 76, 89, 4, 37], ⟨479, true, (128909/1000000)⟩⟩, ⟨.polynomial 41, [43, 26, 14, 23, 89, 96, 39], ⟨47, true, (27929/100000)⟩⟩, ⟨.polynomial 15, [45, 86, 93, 100, 98, 8, 66], ⟨26, true, (42419/200000)⟩⟩, ⟨.polynomial 42, [9, 48, 87, 95, 22, 16, 42], ⟨256, true, (14043/100000)⟩⟩, ⟨.polynomial 17, [89, 100, 19, 91, 44, 5, 75], ⟨146, true, (31413/250000)⟩⟩, ⟨.polynomial 55, [48, 83, 95, 30, 14, 87, 75], ⟨127, true, (164679/1000000)⟩⟩, ⟨.polynomial 54, [49, 84, 8, 95, 105, 5, 73], ⟨79, true, (93747/1000000)⟩⟩, ⟨.polynomial 21, [4, 103, 98], ⟨24, true, (79619/200000)⟩⟩]
def state30 : List Endpoint := [⟨24, true, (79619/200000)⟩, ⟨79, true, (93747/1000000)⟩, ⟨127, true, (164679/1000000)⟩, ⟨146, true, (31413/250000)⟩, ⟨256, true, (14043/100000)⟩, ⟨26, true, (42419/200000)⟩, ⟨47, true, (27929/100000)⟩, ⟨479, true, (128909/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨24, true, (79619/200000)⟩, ⟨79, true, (93747/1000000)⟩, ⟨127, true, (164679/1000000)⟩, ⟨146, true, (31413/250000)⟩, ⟨256, true, (14043/100000)⟩, ⟨26, true, (42419/200000)⟩, ⟨47, true, (27929/100000)⟩, ⟨479, true, (128909/1000000)⟩, ⟨129, true, (127703/1000000)⟩, ⟨456, true, (4993/50000)⟩, ⟨14, true, (7053/20000)⟩, ⟨248, true, (64873/500000)⟩, ⟨358, true, (145461/1000000)⟩, ⟨235, true, (143191/1000000)⟩, ⟨123, true, (53529/500000)⟩, ⟨29, true, (66047/500000)⟩, ⟨234, true, (2643/25000)⟩, ⟨145, true, (65213/200000)⟩, ⟨269, true, (183461/500000)⟩, ⟨15, true, (12491/40000)⟩, ⟨34, true, (394977/1000000)⟩, ⟨457, true, (28013/200000)⟩, ⟨37, true, (73027/200000)⟩, ⟨16, true, (318633/1000000)⟩, ⟨17, true, (5051/40000)⟩, ⟨47, false, (253667/500000)⟩, ⟨27, false, (460713/1000000)⟩, ⟨67, false, (107039/250000)⟩, ⟨478, false, (107267/200000)⟩, ⟨69, false, (679231/1000000)⟩, ⟨26, false, (493217/1000000)⟩, ⟨149, false, (258389/500000)⟩, ⟨145, false, (258389/500000)⟩, ⟨345, false, (234793/500000)⟩, ⟨129, false, (66441568261/125000000000)⟩, ⟨249, false, (438093/500000)⟩, ⟨124, false, (87187853397/100000000000)⟩, ⟨245, false, (1699269837/2500000000)⟩, ⟨59, false, (654288605079/1000000000000)⟩, ⟨49, false, (415568444633/500000000000)⟩, ⟨35, false, (174219/200000)⟩, ⟨34, false, (39852218221/50000000000)⟩, ⟨29, false, (138210675591/250000000000)⟩, ⟨28, false, (230923237801/500000000000)⟩, ⟨24, false, (84902106803/125000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (265207/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (241611/500000)⟩, ⟨279, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (241611/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (265207/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 17, 18, 21, 22, 23, 25, 26, 30, 31, 33, 34, 35, 37, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 23, [6, 1, 7], ⟨49, true, (250973/500000)⟩⟩, ⟨.polynomial 24, [61, 5, 10], ⟨245, true, (33329/100000)⟩⟩, ⟨.polynomial 44, [37, 60, 9], ⟨247, false, (654277/1000000)⟩⟩, ⟨.polynomial 51, [59, 56, 12], ⟨345, true, (14293/50000)⟩⟩, ⟨.polynomial 45, [26, 31], ⟨36, true, (42463/200000)⟩⟩, ⟨.polynomial 26, [24], ⟨13, true, (12491/40000)⟩⟩, ⟨.polynomial 27, [23], ⟨134, false, (134787/200000)⟩⟩, ⟨.polynomial 28, [3], ⟨135, false, (35707/50000)⟩⟩]
def state31 : List Endpoint := [⟨135, false, (35707/50000)⟩, ⟨134, false, (134787/200000)⟩, ⟨13, true, (12491/40000)⟩, ⟨36, true, (42463/200000)⟩, ⟨345, true, (14293/50000)⟩, ⟨247, false, (654277/1000000)⟩, ⟨245, true, (33329/100000)⟩, ⟨49, true, (250973/500000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [52, 68, 73, 13, 23, 43], ⟨269, false, (618161/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [53, 69, 74, 14, 3, 23, 2], ⟨136, false, (215983/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [54, 70, 75, 15, 9, 69], ⟨469, true, (163751/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [55, 71, 76, 16, 35, 13, 62], ⟨167, true, (10737/100000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [53, 68, 77, 7, 31, 66, 29], ⟨156, true, (341401/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [51, 61, 14, 77, 13, 11, 72], ⟨247, true, (98443/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [52, 62, 15, 78, 19, 18, 32], ⟨267, true, (182809/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [53, 63, 16, 79, 80, 24, 4], ⟨467, true, (104039/1000000)⟩⟩]
def state32 : List Endpoint := [⟨467, true, (104039/1000000)⟩, ⟨267, true, (182809/1000000)⟩, ⟨247, true, (98443/250000)⟩, ⟨156, true, (341401/1000000)⟩, ⟨167, true, (10737/100000)⟩, ⟨469, true, (163751/1000000)⟩, ⟨136, false, (215983/500000)⟩, ⟨269, false, (618161/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [53, 25, 20, 76, 78, 71, 28], ⟨368, true, (100177/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,7, false⟩, [14, 1, 2, 77, 43, 42], ⟨67, false, (13369/31250)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 1,9, false⟩, [53, 7, 36, 78, 52, 49], ⟨169, false, (58617/125000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,2, true⟩, [10, 64, 77, 4, 49, 61], ⟨27, false, (4607/10000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,4, true⟩, [11, 65, 78, 5, 20, 85, 59], ⟨47, false, (507171/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [12, 66, 79, 6, 89, 44, 84], ⟨17, true, (25389/200000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,9, false⟩, [13, 67, 80, 7, 81, 11], ⟨479, true, (25809/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [56, 32, 76, 79, 17, 33, 42], ⟨16, true, (320271/1000000)⟩⟩]
def state33 : List Endpoint := [⟨16, true, (320271/1000000)⟩, ⟨479, true, (25809/200000)⟩, ⟨17, true, (25389/200000)⟩, ⟨47, false, (507171/1000000)⟩, ⟨27, false, (4607/10000)⟩, ⟨169, false, (58617/125000)⟩, ⟨67, false, (13369/31250)⟩, ⟨368, true, (100177/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [56, 73, 75, 45, 44, 91, 18], ⟨37, true, (183207/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [57, 74, 76, 46, 41, 38, 39], ⟨237, true, (4513/40000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [58, 75, 77, 47, 59, 19], ⟨347, false, (257939/500000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 2,3, false⟩, [55, 73, 77, 11, 43, 1, 89], ⟨236, true, (98643/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [9, 73, 75, 16, 45, 37, 80], ⟨457, true, (70291/500000)⟩⟩, ⟨.polynomial 1, [24, 94, 85], ⟨34, true, (79663/200000)⟩⟩, ⟨.polynomial 30, [36, 31, 7], ⟨49, true, (251041/500000)⟩⟩, ⟨.polynomial 31, [95, 9, 80], ⟨15, true, (62589/200000)⟩⟩]
def state34 : List Endpoint := [⟨15, true, (62589/200000)⟩, ⟨49, true, (251041/500000)⟩, ⟨34, true, (79663/200000)⟩, ⟨457, true, (70291/500000)⟩, ⟨236, true, (98643/1000000)⟩, ⟨347, false, (257939/500000)⟩, ⟨237, true, (4513/40000)⟩, ⟨37, true, (183207/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 32, [17, 90, 77], ⟨269, true, (368809/1000000)⟩⟩, ⟨.polynomial 33, [4, 84, 82], ⟨145, true, (163291/500000)⟩⟩, ⟨.polynomial 34, [85, 11, 81], ⟨149, true, (63009/200000)⟩⟩, ⟨.polynomial 46, [19, 85, 81], ⟨478, true, (290039/1000000)⟩⟩, ⟨.polynomial 56, [24, 83, 81], ⟨169, true, (29337/100000)⟩⟩, ⟨.polynomial 36, [106, 48, 37, 99, 80], ⟨234, true, (106289/1000000)⟩⟩, ⟨.polynomial 5, [38, 46, 106, 97, 74], ⟨29, true, (66167/500000)⟩⟩, ⟨.polynomial 37, [108, 93, 33, 52, 79], ⟨123, true, (2699/25000)⟩⟩]
def state35 : List Endpoint := [⟨123, true, (2699/25000)⟩, ⟨29, true, (66167/500000)⟩, ⟨234, true, (106289/1000000)⟩, ⟨169, true, (29337/100000)⟩, ⟨478, true, (290039/1000000)⟩, ⟨149, true, (63009/200000)⟩, ⟨145, true, (163291/500000)⟩, ⟨269, true, (368809/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨123, true, (2699/25000)⟩, ⟨29, true, (66167/500000)⟩, ⟨234, true, (106289/1000000)⟩, ⟨169, true, (29337/100000)⟩, ⟨478, true, (290039/1000000)⟩, ⟨149, true, (63009/200000)⟩, ⟨145, true, (163291/500000)⟩, ⟨269, true, (368809/1000000)⟩, ⟨15, true, (62589/200000)⟩, ⟨49, true, (251041/500000)⟩, ⟨34, true, (79663/200000)⟩, ⟨457, true, (70291/500000)⟩, ⟨236, true, (98643/1000000)⟩, ⟨347, false, (257939/500000)⟩, ⟨37, true, (183207/500000)⟩, ⟨16, true, (320271/1000000)⟩, ⟨17, true, (25389/200000)⟩, ⟨47, false, (507171/1000000)⟩, ⟨27, false, (4607/10000)⟩, ⟨67, false, (13369/31250)⟩, ⟨368, true, (100177/1000000)⟩, ⟨247, true, (98443/250000)⟩, ⟨156, true, (341401/1000000)⟩, ⟨136, false, (215983/500000)⟩, ⟨269, false, (618161/1000000)⟩, ⟨135, false, (35707/50000)⟩, ⟨134, false, (134787/200000)⟩, ⟨13, true, (12491/40000)⟩, ⟨345, true, (14293/50000)⟩, ⟨24, true, (79619/200000)⟩, ⟨146, true, (31413/250000)⟩, ⟨26, true, (42419/200000)⟩, ⟨358, true, (145461/1000000)⟩, ⟨478, false, (107267/200000)⟩, ⟨69, false, (679231/1000000)⟩, ⟨26, false, (493217/1000000)⟩, ⟨149, false, (258389/500000)⟩, ⟨145, false, (258389/500000)⟩, ⟨345, false, (234793/500000)⟩, ⟨129, false, (66441568261/125000000000)⟩, ⟨249, false, (438093/500000)⟩, ⟨124, false, (87187853397/100000000000)⟩, ⟨245, false, (1699269837/2500000000)⟩, ⟨59, false, (654288605079/1000000000000)⟩, ⟨49, false, (415568444633/500000000000)⟩, ⟨35, false, (174219/200000)⟩, ⟨34, false, (39852218221/50000000000)⟩, ⟨29, false, (138210675591/250000000000)⟩, ⟨28, false, (230923237801/500000000000)⟩, ⟨24, false, (84902106803/125000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (265207/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (241611/500000)⟩, ⟨279, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (241611/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (265207/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 18, 19, 20, 22, 23, 26, 27, 30, 31, 32, 33, 34, 36, 40, 43, 45, 52, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 47, [27, 32, 71, 59, 45], ⟨138, true, (108773/1000000)⟩⟩, ⟨.polynomial 48, [1, 59, 13, 60, 24], ⟨235, true, (144367/1000000)⟩⟩, ⟨.polynomial 38, [61, 22, 60, 1, 25], ⟨358, true, (73213/500000)⟩⟩, ⟨.polynomial 10, [73, 67, 12, 68, 52], ⟨469, true, (16377/100000)⟩⟩, ⟨.polynomial 49, [6, 8, 25, 64, 17], ⟨248, true, (26149/200000)⟩⟩, ⟨.polynomial 39, [32, 11, 13, 67, 30], ⟨14, true, (354559/1000000)⟩⟩, ⟨.polynomial 57, [37, 9, 21, 13, 40], ⟨126, true, (265507/1000000)⟩⟩, ⟨.polynomial 50, [68, 29, 65, 37, 30], ⟨456, true, (50277/500000)⟩⟩]
def state36 : List Endpoint := [⟨456, true, (50277/500000)⟩, ⟨126, true, (265507/1000000)⟩, ⟨14, true, (354559/1000000)⟩, ⟨248, true, (26149/200000)⟩, ⟨469, true, (16377/100000)⟩, ⟨358, true, (73213/500000)⟩, ⟨235, true, (144367/1000000)⟩, ⟨138, true, (108773/1000000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 13, [9, 13, 76, 72, 52], ⟨129, true, (15977/125000)⟩⟩, ⟨.polynomial 14, [73, 59, 72, 5, 33], ⟨479, true, (16131/125000)⟩⟩, ⟨.polynomial 41, [38, 26, 16, 24, 72, 79, 35], ⟨47, true, (140653/500000)⟩⟩, ⟨.polynomial 15, [40, 69, 76, 83, 81, 9, 49], ⟨26, true, (212479/1000000)⟩⟩, ⟨.polynomial 42, [10, 42, 70, 78, 24, 18, 38], ⟨256, true, (707/5000)⟩⟩, ⟨.polynomial 17, [72, 83, 21, 74, 40, 5, 58], ⟨146, true, (63043/500000)⟩⟩, ⟨.polynomial 55, [43, 66, 78, 30, 15, 70, 58], ⟨127, true, (165351/1000000)⟩⟩, ⟨.polynomial 54, [44, 67, 9, 78, 88, 5, 56], ⟨79, true, (94047/1000000)⟩⟩]
def state37 : List Endpoint := [⟨79, true, (94047/1000000)⟩, ⟨127, true, (165351/1000000)⟩, ⟨146, true, (63043/500000)⟩, ⟨256, true, (707/5000)⟩, ⟨26, true, (212479/1000000)⟩, ⟨47, true, (140653/500000)⟩, ⟨479, true, (16131/125000)⟩, ⟨129, true, (15977/125000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 21, [4, 86, 81], ⟨24, true, (398479/1000000)⟩⟩, ⟨.polynomial 23, [6, 1, 7], ⟨49, true, (504401/1000000)⟩⟩, ⟨.polynomial 24, [83, 5, 10], ⟨245, true, (167477/500000)⟩⟩, ⟨.polynomial 58, [84, 12, 5], ⟨124, true, (484593/1000000)⟩⟩, ⟨.polynomial 44, [60, 83, 10], ⟨247, false, (327069/500000)⟩⟩, ⟨.polynomial 51, [82, 79, 13], ⟨345, true, (143277/500000)⟩⟩, ⟨.polynomial 45, [36, 41], ⟨36, true, (213183/1000000)⟩⟩, ⟨.polynomial 26, [31], ⟨13, true, (62589/200000)⟩⟩]
def state38 : List Endpoint := [⟨13, true, (62589/200000)⟩, ⟨36, true, (213183/1000000)⟩, ⟨345, true, (143277/500000)⟩, ⟨247, false, (327069/500000)⟩, ⟨124, true, (484593/1000000)⟩, ⟨245, true, (167477/500000)⟩, ⟨49, true, (504401/1000000)⟩, ⟨24, true, (398479/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 27, [30], ⟨134, false, (336709/500000)⟩⟩, ⟨.polynomial 28, [3], ⟨135, false, (356723/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [75, 91, 96, 14, 27, 66], ⟨269, false, (38633/62500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [76, 92, 97, 15, 3, 27, 2], ⟨136, false, (3451/8000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [77, 93, 98, 16, 10, 92], ⟨469, true, (164087/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [78, 94, 99, 17, 45, 14, 85], ⟨167, true, (53777/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [76, 91, 100, 7, 38, 89, 36], ⟨156, true, (170983/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [74, 84, 15, 100, 14, 12, 95], ⟨247, true, (395017/1000000)⟩⟩]
def state39 : List Endpoint := [⟨247, true, (395017/1000000)⟩, ⟨156, true, (170983/500000)⟩, ⟨167, true, (53777/500000)⟩, ⟨469, true, (164087/1000000)⟩, ⟨136, false, (3451/8000)⟩, ⟨269, false, (38633/62500)⟩, ⟨135, false, (356723/500000)⟩, ⟨134, false, (336709/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [75, 85, 16, 101, 20, 19, 39], ⟨267, true, (91913/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [76, 86, 17, 102, 103, 25, 4], ⟨467, true, (10419/100000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [76, 26, 21, 99, 101, 94, 31], ⟨368, true, (100309/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,7, false⟩, [14, 1, 2, 100, 53, 52], ⟨67, false, (26729/62500)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 1,9, false⟩, [76, 7, 43, 101, 75, 72], ⟨169, false, (93781/200000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,2, true⟩, [10, 87, 100, 4, 72, 84], ⟨27, false, (92139/200000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,4, true⟩, [11, 88, 101, 5, 21, 108, 82], ⟨47, false, (63387/125000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [12, 89, 102, 6, 112, 54, 107], ⟨17, true, (127193/1000000)⟩⟩]
def state40 : List Endpoint := [⟨17, true, (127193/1000000)⟩, ⟨47, false, (63387/125000)⟩, ⟨27, false, (92139/200000)⟩, ⟨169, false, (93781/200000)⟩, ⟨67, false, (26729/62500)⟩, ⟨368, true, (100309/1000000)⟩, ⟨467, true, (10419/100000)⟩, ⟨267, true, (91913/500000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨17, true, (127193/1000000)⟩, ⟨47, false, (63387/125000)⟩, ⟨27, false, (92139/200000)⟩, ⟨169, false, (93781/200000)⟩, ⟨67, false, (26729/62500)⟩, ⟨368, true, (100309/1000000)⟩, ⟨467, true, (10419/100000)⟩, ⟨267, true, (91913/500000)⟩, ⟨247, true, (395017/1000000)⟩, ⟨156, true, (170983/500000)⟩, ⟨167, true, (53777/500000)⟩, ⟨469, true, (164087/1000000)⟩, ⟨136, false, (3451/8000)⟩, ⟨269, false, (38633/62500)⟩, ⟨135, false, (356723/500000)⟩, ⟨134, false, (336709/500000)⟩, ⟨13, true, (62589/200000)⟩, ⟨36, true, (213183/1000000)⟩, ⟨345, true, (143277/500000)⟩, ⟨124, true, (484593/1000000)⟩, ⟨24, true, (398479/1000000)⟩, ⟨79, true, (94047/1000000)⟩, ⟨146, true, (63043/500000)⟩, ⟨26, true, (212479/1000000)⟩, ⟨47, true, (140653/500000)⟩, ⟨129, true, (15977/125000)⟩, ⟨456, true, (50277/500000)⟩, ⟨14, true, (354559/1000000)⟩, ⟨248, true, (26149/200000)⟩, ⟨358, true, (73213/500000)⟩, ⟨235, true, (144367/1000000)⟩, ⟨123, true, (2699/25000)⟩, ⟨234, true, (106289/1000000)⟩, ⟨145, true, (163291/500000)⟩, ⟨15, true, (62589/200000)⟩, ⟨34, true, (79663/200000)⟩, ⟨457, true, (70291/500000)⟩, ⟨478, false, (107267/200000)⟩, ⟨69, false, (679231/1000000)⟩, ⟨26, false, (493217/1000000)⟩, ⟨149, false, (258389/500000)⟩, ⟨145, false, (258389/500000)⟩, ⟨345, false, (234793/500000)⟩, ⟨129, false, (66441568261/125000000000)⟩, ⟨249, false, (438093/500000)⟩, ⟨124, false, (87187853397/100000000000)⟩, ⟨245, false, (1699269837/2500000000)⟩, ⟨59, false, (654288605079/1000000000000)⟩, ⟨49, false, (415568444633/500000000000)⟩, ⟨35, false, (174219/200000)⟩, ⟨34, false, (39852218221/50000000000)⟩, ⟨29, false, (138210675591/250000000000)⟩, ⟨28, false, (230923237801/500000000000)⟩, ⟨24, false, (84902106803/125000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (265207/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (241611/500000)⟩, ⟨279, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (265207/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 23, 24, 26, 28, 29, 31, 32, 34, 35, 37, 38, 40, 42, 46, 48, 50, 51, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 112, 113, 114] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(2,6,9), 7, 4,9, false⟩, [13, 54, 67, 7, 68, 11], ⟨479, true, (64551/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [43, 27, 63, 66, 17, 28, 35], ⟨16, true, (160593/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [43, 60, 62, 38, 37, 77, 18], ⟨37, true, (91861/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [44, 61, 63, 39, 35, 33, 34], ⟨237, true, (28399/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [45, 62, 64, 40, 46, 19], ⟨347, false, (128887/250000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 2,3, false⟩, [42, 60, 64, 11, 37, 1, 75], ⟨236, true, (791/8000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [9, 60, 62, 16, 39, 32, 67], ⟨457, true, (5633/40000)⟩⟩, ⟨.polynomial 1, [24, 80, 72], ⟨34, true, (399183/1000000)⟩⟩]
def state41 : List Endpoint := [⟨34, true, (399183/1000000)⟩, ⟨457, true, (5633/40000)⟩, ⟨236, true, (791/8000)⟩, ⟨347, false, (128887/250000)⟩, ⟨237, true, (28399/250000)⟩, ⟨37, true, (91861/250000)⟩, ⟨16, true, (160593/500000)⟩, ⟨479, true, (64551/500000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 30, [32, 29, 7], ⟨49, true, (100891/200000)⟩⟩, ⟨.polynomial 31, [81, 9, 67], ⟨15, true, (313193/1000000)⟩⟩, ⟨.polynomial 32, [17, 77, 64], ⟨269, true, (184913/500000)⟩⟩, ⟨.polynomial 33, [4, 71, 69], ⟨145, true, (13073/40000)⟩⟩, ⟨.polynomial 34, [72, 11, 68], ⟨149, true, (157551/500000)⟩⟩, ⟨.polynomial 46, [19, 72, 68], ⟨478, true, (29019/100000)⟩⟩, ⟨.polynomial 56, [24, 70, 68], ⟨169, true, (146777/500000)⟩⟩, ⟨.polynomial 36, [92, 43, 35, 85, 67], ⟨234, true, (106567/1000000)⟩⟩]
def state42 : List Endpoint := [⟨234, true, (106567/1000000)⟩, ⟨169, true, (146777/500000)⟩, ⟨478, true, (29019/100000)⟩, ⟨149, true, (157551/500000)⟩, ⟨145, true, (13073/40000)⟩, ⟨269, true, (184913/500000)⟩, ⟨15, true, (313193/1000000)⟩, ⟨49, true, (100891/200000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 5, [36, 41, 92, 84, 61], ⟨29, true, (66221/500000)⟩⟩, ⟨.polynomial 37, [94, 80, 33, 47, 66], ⟨123, true, (27123/250000)⟩⟩, ⟨.polynomial 47, [34, 47, 92, 81, 67], ⟨138, true, (6827/62500)⟩⟩, ⟨.polynomial 48, [1, 81, 13, 82, 31], ⟨235, true, (28993/200000)⟩⟩, ⟨.polynomial 38, [83, 25, 82, 1, 32], ⟨358, true, (18361/125000)⟩⟩, ⟨.polynomial 10, [94, 89, 12, 90, 74], ⟨469, true, (32819/200000)⟩⟩, ⟨.polynomial 49, [6, 8, 30, 86, 17], ⟨248, true, (131241/1000000)⟩⟩, ⟨.polynomial 39, [39, 11, 13, 89, 37], ⟨14, true, (71097/200000)⟩⟩]
def state43 : List Endpoint := [⟨14, true, (71097/200000)⟩, ⟨248, true, (131241/1000000)⟩, ⟨469, true, (32819/200000)⟩, ⟨358, true, (18361/125000)⟩, ⟨235, true, (28993/200000)⟩, ⟨138, true, (6827/62500)⟩, ⟨123, true, (27123/250000)⟩, ⟨29, true, (66221/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 57, [47, 9, 22, 13, 62], ⟨126, true, (66677/250000)⟩⟩, ⟨.polynomial 50, [90, 34, 87, 47, 37], ⟨456, true, (100907/1000000)⟩⟩, ⟨.polynomial 13, [9, 13, 97, 94, 74], ⟨129, true, (63933/500000)⟩⟩, ⟨.polynomial 14, [95, 81, 94, 5, 40], ⟨479, true, (8069/62500)⟩⟩, ⟨.polynomial 41, [46, 28, 16, 25, 94, 100, 42], ⟨47, true, (353/1250)⟩⟩, ⟨.polynomial 15, [49, 91, 98, 104, 102, 9, 71], ⟨26, true, (106337/500000)⟩⟩, ⟨.polynomial 42, [10, 52, 92, 49, 24, 18, 45], ⟨256, true, (142051/1000000)⟩⟩, ⟨.polynomial 17, [94, 104, 21, 96, 47, 5, 80], ⟨146, true, (31579/250000)⟩⟩]
def state44 : List Endpoint := [⟨146, true, (31579/250000)⟩, ⟨256, true, (142051/1000000)⟩, ⟨26, true, (106337/500000)⟩, ⟨47, true, (353/1250)⟩, ⟨479, true, (8069/62500)⟩, ⟨129, true, (63933/500000)⟩, ⟨456, true, (100907/1000000)⟩, ⟨126, true, (66677/250000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨146, true, (31579/250000)⟩, ⟨256, true, (142051/1000000)⟩, ⟨26, true, (106337/500000)⟩, ⟨47, true, (353/1250)⟩, ⟨479, true, (8069/62500)⟩, ⟨129, true, (63933/500000)⟩, ⟨456, true, (100907/1000000)⟩, ⟨126, true, (66677/250000)⟩, ⟨14, true, (71097/200000)⟩, ⟨248, true, (131241/1000000)⟩, ⟨358, true, (18361/125000)⟩, ⟨235, true, (28993/200000)⟩, ⟨123, true, (27123/250000)⟩, ⟨29, true, (66221/500000)⟩, ⟨234, true, (106567/1000000)⟩, ⟨145, true, (13073/40000)⟩, ⟨269, true, (184913/500000)⟩, ⟨15, true, (313193/1000000)⟩, ⟨34, true, (399183/1000000)⟩, ⟨457, true, (5633/40000)⟩, ⟨37, true, (91861/250000)⟩, ⟨16, true, (160593/500000)⟩, ⟨17, true, (127193/1000000)⟩, ⟨47, false, (63387/125000)⟩, ⟨27, false, (92139/200000)⟩, ⟨67, false, (26729/62500)⟩, ⟨24, true, (398479/1000000)⟩, ⟨478, false, (107267/200000)⟩, ⟨69, false, (679231/1000000)⟩, ⟨26, false, (493217/1000000)⟩, ⟨149, false, (258389/500000)⟩, ⟨145, false, (258389/500000)⟩, ⟨345, false, (234793/500000)⟩, ⟨129, false, (66441568261/125000000000)⟩, ⟨249, false, (438093/500000)⟩, ⟨124, false, (87187853397/100000000000)⟩, ⟨245, false, (1699269837/2500000000)⟩, ⟨59, false, (654288605079/1000000000000)⟩, ⟨49, false, (415568444633/500000000000)⟩, ⟨35, false, (174219/200000)⟩, ⟨34, false, (39852218221/50000000000)⟩, ⟨29, false, (138210675591/250000000000)⟩, ⟨28, false, (230923237801/500000000000)⟩, ⟨24, false, (84902106803/125000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (265207/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (241611/500000)⟩, ⟨279, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (265207/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 15, 16, 20, 21, 22, 24, 25, 29, 30, 32, 33, 34, 36, 52, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 55, [26, 46, 58, 22, 13, 50, 38], ⟨127, true, (165613/1000000)⟩⟩, ⟨.polynomial 54, [27, 47, 9, 58, 67, 5, 36], ⟨79, true, (94193/1000000)⟩⟩, ⟨.polynomial 21, [4, 65, 61], ⟨24, true, (199337/500000)⟩⟩, ⟨.polynomial 23, [6, 1, 7], ⟨49, true, (505697/1000000)⟩⟩, ⟨.polynomial 58, [63, 11, 4], ⟨124, true, (60753/125000)⟩⟩, ⟨.polynomial 44, [39, 62, 9], ⟨247, false, (327041/500000)⟩⟩, ⟨.polynomial 51, [61, 58, 12], ⟨345, true, (286907/1000000)⟩⟩, ⟨.polynomial 45, [27, 32], ⟨36, true, (106917/500000)⟩⟩]
def state45 : List Endpoint := [⟨36, true, (106917/500000)⟩, ⟨345, true, (286907/1000000)⟩, ⟨247, false, (327041/500000)⟩, ⟨124, true, (60753/125000)⟩, ⟨49, true, (505697/1000000)⟩, ⟨24, true, (199337/500000)⟩, ⟨79, true, (94193/1000000)⟩, ⟨127, true, (165613/1000000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 26, [25], ⟨13, true, (313193/1000000)⟩⟩, ⟨.polynomial 27, [24], ⟨134, false, (26927/40000)⟩⟩, ⟨.polynomial 28, [3], ⟨135, false, (713093/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [54, 70, 74, 13, 24, 45], ⟨269, false, (618113/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [55, 71, 75, 14, 3, 24, 2], ⟨136, false, (107773/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [56, 72, 76, 15, 9, 71], ⟨469, true, (32853/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [57, 73, 77, 16, 36, 13, 64], ⟨167, true, (13453/125000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [55, 70, 78, 7, 32, 68, 30], ⟨156, true, (68439/200000)⟩⟩]
def state46 : List Endpoint := [⟨156, true, (68439/200000)⟩, ⟨167, true, (13453/125000)⟩, ⟨469, true, (32853/200000)⟩, ⟨136, false, (107773/250000)⟩, ⟨269, false, (618113/1000000)⟩, ⟨135, false, (713093/1000000)⟩, ⟨134, false, (26927/40000)⟩, ⟨13, true, (313193/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [53, 63, 14, 78, 18, 17, 32], ⟨267, true, (36893/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [54, 64, 15, 79, 80, 23, 3], ⟨467, true, (104267/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [54, 24, 19, 77, 78, 72, 28], ⟨368, true, (100373/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,7, false⟩, [13, 1, 2, 78, 43, 42], ⟨67, false, (427599/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 1,9, false⟩, [54, 6, 36, 79, 53, 50], ⟨169, false, (58611/125000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,2, true⟩, [9, 65, 78, 4, 50, 62], ⟨27, false, (115173/250000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,4, true⟩, [10, 66, 79, 5, 19, 85, 60], ⟨47, false, (507059/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [11, 67, 80, 6, 89, 44, 84], ⟨17, true, (31833/250000)⟩⟩]
def state47 : List Endpoint := [⟨17, true, (31833/250000)⟩, ⟨47, false, (507059/1000000)⟩, ⟨27, false, (115173/250000)⟩, ⟨169, false, (58611/125000)⟩, ⟨67, false, (427599/1000000)⟩, ⟨368, true, (100373/1000000)⟩, ⟨467, true, (104267/1000000)⟩, ⟨267, true, (36893/200000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(2,6,9), 7, 4,9, false⟩, [12, 68, 81, 7, 82, 10], ⟨479, true, (32283/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [57, 31, 77, 80, 16, 33, 42], ⟨16, true, (10049/31250)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [57, 74, 76, 45, 44, 91, 17], ⟨37, true, (367759/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [58, 75, 77, 46, 41, 38, 39], ⟨237, true, (114001/1000000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 2,3, false⟩, [55, 73, 77, 10, 42, 0, 88], ⟨236, true, (49497/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [8, 73, 75, 14, 44, 35, 80], ⟨457, true, (28189/200000)⟩⟩, ⟨.polynomial 1, [22, 93, 85], ⟨34, true, (199917/500000)⟩⟩, ⟨.polynomial 30, [34, 29, 6], ⟨49, true, (20229/40000)⟩⟩]
def state48 : List Endpoint := [⟨49, true, (20229/40000)⟩, ⟨34, true, (199917/500000)⟩, ⟨457, true, (28189/200000)⟩, ⟨236, true, (49497/500000)⟩, ⟨237, true, (114001/1000000)⟩, ⟨37, true, (367759/1000000)⟩, ⟨16, true, (10049/31250)⟩, ⟨479, true, (32283/250000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 31, [94, 8, 80], ⟨15, true, (78333/250000)⟩⟩, ⟨.polynomial 32, [16, 90, 77], ⟨269, true, (74093/200000)⟩⟩, ⟨.polynomial 33, [4, 84, 82], ⟨145, true, (65389/200000)⟩⟩, ⟨.polynomial 34, [85, 10, 81], ⟨149, true, (78783/250000)⟩⟩, ⟨.polynomial 56, [21, 82, 80], ⟨169, true, (36703/125000)⟩⟩, ⟨.polynomial 36, [104, 46, 34, 97, 79], ⟨234, true, (53353/500000)⟩⟩, ⟨.polynomial 5, [35, 43, 104, 96, 73], ⟨29, true, (66247/500000)⟩⟩, ⟨.polynomial 37, [106, 92, 30, 50, 78], ⟨123, true, (27187/250000)⟩⟩]
def state49 : List Endpoint := [⟨123, true, (27187/250000)⟩, ⟨29, true, (66247/500000)⟩, ⟨234, true, (53353/500000)⟩, ⟨169, true, (36703/125000)⟩, ⟨149, true, (78783/250000)⟩, ⟨145, true, (65389/200000)⟩, ⟨269, true, (74093/200000)⟩, ⟨15, true, (78333/250000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨123, true, (27187/250000)⟩, ⟨29, true, (66247/500000)⟩, ⟨234, true, (53353/500000)⟩, ⟨169, true, (36703/125000)⟩, ⟨149, true, (78783/250000)⟩, ⟨145, true, (65389/200000)⟩, ⟨269, true, (74093/200000)⟩, ⟨15, true, (78333/250000)⟩, ⟨49, true, (20229/40000)⟩, ⟨34, true, (199917/500000)⟩, ⟨457, true, (28189/200000)⟩, ⟨236, true, (49497/500000)⟩, ⟨37, true, (367759/1000000)⟩, ⟨16, true, (10049/31250)⟩, ⟨17, true, (31833/250000)⟩, ⟨47, false, (507059/1000000)⟩, ⟨27, false, (115173/250000)⟩, ⟨67, false, (427599/1000000)⟩, ⟨368, true, (100373/1000000)⟩, ⟨156, true, (68439/200000)⟩, ⟨136, false, (107773/250000)⟩, ⟨269, false, (618113/1000000)⟩, ⟨135, false, (713093/1000000)⟩, ⟨134, false, (26927/40000)⟩, ⟨13, true, (313193/1000000)⟩, ⟨345, true, (286907/1000000)⟩, ⟨124, true, (60753/125000)⟩, ⟨24, true, (199337/500000)⟩, ⟨146, true, (31579/250000)⟩, ⟨26, true, (106337/500000)⟩, ⟨358, true, (18361/125000)⟩, ⟨478, false, (107267/200000)⟩, ⟨69, false, (679231/1000000)⟩, ⟨26, false, (493217/1000000)⟩, ⟨149, false, (258389/500000)⟩, ⟨145, false, (258389/500000)⟩, ⟨345, false, (234793/500000)⟩, ⟨129, false, (66441568261/125000000000)⟩, ⟨249, false, (438093/500000)⟩, ⟨124, false, (87187853397/100000000000)⟩, ⟨245, false, (1699269837/2500000000)⟩, ⟨59, false, (654288605079/1000000000000)⟩, ⟨49, false, (415568444633/500000000000)⟩, ⟨35, false, (174219/200000)⟩, ⟨34, false, (39852218221/50000000000)⟩, ⟨29, false, (138210675591/250000000000)⟩, ⟨24, false, (84902106803/125000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (265207/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (241611/500000)⟩, ⟨279, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (265207/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 17, 18, 20, 21, 24, 27, 28, 29, 30, 31, 33, 35, 37, 40, 42, 50, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.polynomial 47, [24, 30, 67, 56, 43], ⟨138, true, (342/3125)⟩⟩, ⟨.polynomial 48, [1, 56, 12, 57, 21], ⟨235, true, (72631/500000)⟩⟩, ⟨.polynomial 38, [58, 20, 57, 1, 22], ⟨358, true, (36777/250000)⟩⟩, ⟨.polynomial 10, [69, 64, 11, 65, 49], ⟨469, true, (164269/1000000)⟩⟩, ⟨.polynomial 39, [28, 9, 11, 63, 26], ⟨14, true, (177961/500000)⟩⟩, ⟨.polynomial 57, [34, 8, 18, 11, 37], ⟨126, true, (10693/40000)⟩⟩, ⟨.polynomial 50, [64, 25, 61, 34, 26], ⟨456, true, (6317/62500)⟩⟩, ⟨.polynomial 13, [8, 11, 71, 68, 49], ⟨129, true, (127891/1000000)⟩⟩]
def state50 : List Endpoint := [⟨129, true, (127891/1000000)⟩, ⟨456, true, (6317/62500)⟩, ⟨126, true, (10693/40000)⟩, ⟨14, true, (177961/500000)⟩, ⟨469, true, (164269/1000000)⟩, ⟨358, true, (36777/250000)⟩, ⟨235, true, (72631/500000)⟩, ⟨138, true, (342/3125)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 14, [69, 55, 68, 4, 29], ⟨479, true, (129133/1000000)⟩⟩, ⟨.polynomial 41, [34, 23, 14, 21, 68, 74, 31], ⟨47, true, (56573/200000)⟩⟩, ⟨.polynomial 15, [37, 65, 72, 78, 76, 8, 46], ⟨26, true, (212771/1000000)⟩⟩, ⟨.polynomial 42, [9, 39, 66, 37, 22, 16, 34], ⟨256, true, (142481/1000000)⟩⟩, ⟨.polynomial 17, [68, 78, 19, 70, 36, 5, 55], ⟨146, true, (126419/1000000)⟩⟩, ⟨.polynomial 55, [40, 62, 74, 27, 14, 66, 55], ⟨127, true, (165757/1000000)⟩⟩, ⟨.polynomial 54, [41, 63, 9, 74, 83, 5, 53], ⟨79, true, (11783/125000)⟩⟩, ⟨.polynomial 21, [4, 81, 77], ⟨24, true, (398771/1000000)⟩⟩]
def state51 : List Endpoint := [⟨24, true, (398771/1000000)⟩, ⟨79, true, (11783/125000)⟩, ⟨127, true, (165757/1000000)⟩, ⟨146, true, (126419/1000000)⟩, ⟨256, true, (142481/1000000)⟩, ⟨26, true, (212771/1000000)⟩, ⟨47, true, (56573/200000)⟩, ⟨479, true, (129133/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 23, [6, 1, 7], ⟨49, true, (253131/500000)⟩⟩, ⟨.polynomial 58, [79, 11, 4], ⟨124, true, (60843/125000)⟩⟩, ⟨.polynomial 44, [56, 78, 9], ⟨247, false, (654053/1000000)⟩⟩, ⟨.polynomial 51, [77, 74, 12], ⟨345, true, (8971/31250)⟩⟩, ⟨.polynomial 45, [32, 37], ⟨36, true, (214041/1000000)⟩⟩, ⟨.polynomial 26, [28], ⟨13, true, (78333/250000)⟩⟩, ⟨.polynomial 27, [27], ⟨134, false, (134611/200000)⟩⟩, ⟨.polynomial 28, [3], ⟨135, false, (22279/31250)⟩⟩]
def state52 : List Endpoint := [⟨135, false, (22279/31250)⟩, ⟨134, false, (134611/200000)⟩, ⟨13, true, (78333/250000)⟩, ⟨36, true, (214041/1000000)⟩, ⟨345, true, (8971/31250)⟩, ⟨247, false, (654053/1000000)⟩, ⟨124, true, (60843/125000)⟩, ⟨49, true, (253131/500000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [70, 86, 90, 13, 25, 62], ⟨269, false, (309053/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [71, 87, 91, 14, 3, 25, 2], ⟨136, false, (430951/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [72, 88, 92, 15, 9, 87], ⟨469, true, (82171/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [73, 89, 93, 16, 41, 13, 80], ⟨167, true, (53831/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [72, 86, 94, 7, 35, 84, 33], ⟨156, true, (342317/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [70, 79, 14, 94, 18, 17, 35], ⟨267, true, (184877/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [71, 80, 15, 95, 96, 23, 3], ⟨467, true, (104303/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [71, 24, 19, 93, 94, 88, 28], ⟨368, true, (100403/1000000)⟩⟩]
def state53 : List Endpoint := [⟨368, true, (100403/1000000)⟩, ⟨467, true, (104303/1000000)⟩, ⟨267, true, (184877/1000000)⟩, ⟨156, true, (342317/1000000)⟩, ⟨167, true, (53831/500000)⟩, ⟨469, true, (82171/500000)⟩, ⟨136, false, (430951/1000000)⟩, ⟨269, false, (309053/500000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 0,7, false⟩, [13, 1, 2, 94, 48, 47], ⟨67, false, (213783/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 1,9, false⟩, [71, 6, 39, 95, 70, 67], ⟨169, false, (468877/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,2, true⟩, [9, 81, 94, 4, 67, 79], ⟨27, false, (460691/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,4, true⟩, [10, 82, 95, 5, 19, 101, 77], ⟨47, false, (507041/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [11, 83, 96, 6, 105, 49, 100], ⟨17, true, (12739/100000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,9, false⟩, [12, 84, 97, 7, 98, 10], ⟨479, true, (25829/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [74, 31, 93, 96, 16, 33, 45], ⟨16, true, (160883/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [74, 90, 92, 49, 48, 107, 17], ⟨37, true, (73593/200000)⟩⟩]
def state54 : List Endpoint := [⟨37, true, (73593/200000)⟩, ⟨16, true, (160883/500000)⟩, ⟨479, true, (25829/200000)⟩, ⟨17, true, (12739/100000)⟩, ⟨47, false, (507041/1000000)⟩, ⟨27, false, (460691/1000000)⟩, ⟨169, false, (468877/1000000)⟩, ⟨67, false, (213783/500000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨37, true, (73593/200000)⟩, ⟨16, true, (160883/500000)⟩, ⟨479, true, (25829/200000)⟩, ⟨17, true, (12739/100000)⟩, ⟨47, false, (507041/1000000)⟩, ⟨27, false, (460691/1000000)⟩, ⟨169, false, (468877/1000000)⟩, ⟨67, false, (213783/500000)⟩, ⟨368, true, (100403/1000000)⟩, ⟨467, true, (104303/1000000)⟩, ⟨267, true, (184877/1000000)⟩, ⟨156, true, (342317/1000000)⟩, ⟨167, true, (53831/500000)⟩, ⟨136, false, (430951/1000000)⟩, ⟨269, false, (309053/500000)⟩, ⟨135, false, (22279/31250)⟩, ⟨134, false, (134611/200000)⟩, ⟨13, true, (78333/250000)⟩, ⟨36, true, (214041/1000000)⟩, ⟨345, true, (8971/31250)⟩, ⟨124, true, (60843/125000)⟩, ⟨24, true, (398771/1000000)⟩, ⟨79, true, (11783/125000)⟩, ⟨146, true, (126419/1000000)⟩, ⟨47, true, (56573/200000)⟩, ⟨129, true, (127891/1000000)⟩, ⟨456, true, (6317/62500)⟩, ⟨358, true, (36777/250000)⟩, ⟨235, true, (72631/500000)⟩, ⟨123, true, (27187/250000)⟩, ⟨234, true, (53353/500000)⟩, ⟨145, true, (65389/200000)⟩, ⟨457, true, (28189/200000)⟩, ⟨478, false, (107267/200000)⟩, ⟨149, false, (258389/500000)⟩, ⟨145, false, (258389/500000)⟩, ⟨345, false, (234793/500000)⟩, ⟨129, false, (66441568261/125000000000)⟩, ⟨249, false, (438093/500000)⟩, ⟨124, false, (87187853397/100000000000)⟩, ⟨245, false, (1699269837/2500000000)⟩, ⟨59, false, (654288605079/1000000000000)⟩, ⟨49, false, (415568444633/500000000000)⟩, ⟨35, false, (174219/200000)⟩, ⟨34, false, (39852218221/50000000000)⟩, ⟨24, false, (84902106803/125000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (265207/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (241611/500000)⟩, ⟨279, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (265207/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 22, 24, 25, 27, 30, 32, 33, 37, 38, 40, 42, 45, 50, 71, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [35, 50, 52, 32, 30, 28, 29], ⟨237, true, (114201/1000000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 2,3, false⟩, [34, 48, 52, 10, 31, 0, 63], ⟨236, true, (24763/250000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [8, 48, 50, 14, 33, 28, 55], ⟨457, true, (141003/1000000)⟩⟩, ⟨.polynomial 1, [21, 68, 60], ⟨34, true, (400041/1000000)⟩⟩, ⟨.polynomial 30, [28, 26, 6], ⟨49, true, (253137/500000)⟩⟩, ⟨.polynomial 31, [69, 8, 55], ⟨15, true, (31339/100000)⟩⟩, ⟨.polynomial 32, [16, 65, 52], ⟨269, true, (370877/1000000)⟩⟩, ⟨.polynomial 33, [4, 59, 57], ⟨145, true, (327003/1000000)⟩⟩]
def state55 : List Endpoint := [⟨145, true, (327003/1000000)⟩, ⟨269, true, (370877/1000000)⟩, ⟨15, true, (31339/100000)⟩, ⟨49, true, (253137/500000)⟩, ⟨34, true, (400041/1000000)⟩, ⟨457, true, (141003/1000000)⟩, ⟨236, true, (24763/250000)⟩, ⟨237, true, (114201/1000000)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 5, [29, 33, 76, 68, 47], ⟨29, true, (132519/1000000)⟩⟩, ⟨.polynomial 37, [78, 64, 26, 37, 52], ⟨123, true, (54439/500000)⟩⟩, ⟨.polynomial 47, [27, 37, 76, 65, 53], ⟨138, true, (54771/500000)⟩⟩, ⟨.polynomial 48, [1, 65, 9, 66, 24], ⟨235, true, (145409/1000000)⟩⟩, ⟨.polynomial 38, [67, 20, 66, 1, 25], ⟨358, true, (29443/200000)⟩⟩, ⟨.polynomial 10, [78, 73, 8, 74, 58], ⟨469, true, (20543/125000)⟩⟩, ⟨.polynomial 39, [31, 6, 8, 72, 29], ⟨14, true, (356133/1000000)⟩⟩, ⟨.polynomial 50, [72, 26, 69, 38, 28], ⟨456, true, (50577/500000)⟩⟩]
def state56 : List Endpoint := [⟨456, true, (50577/500000)⟩, ⟨14, true, (356133/1000000)⟩, ⟨469, true, (20543/125000)⟩, ⟨358, true, (29443/200000)⟩, ⟨235, true, (145409/1000000)⟩, ⟨138, true, (54771/500000)⟩, ⟨123, true, (54439/500000)⟩, ⟨29, true, (132519/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 14, [76, 62, 75, 2, 30], ⟨479, true, (64573/500000)⟩⟩, ⟨.polynomial 41, [36, 20, 9, 17, 75, 81, 32], ⟨47, true, (283107/1000000)⟩⟩, ⟨.polynomial 15, [39, 72, 79, 85, 83, 6, 54], ⟨26, true, (212819/1000000)⟩⟩, ⟨.polynomial 42, [7, 42, 73, 39, 17, 11, 35], ⟨256, true, (35673/250000)⟩⟩, ⟨.polynomial 17, [75, 85, 14, 77, 37, 4, 63], ⟨146, true, (126471/1000000)⟩⟩, ⟨.polynomial 55, [42, 69, 81, 24, 12, 73, 63], ⟨127, true, (165819/1000000)⟩⟩, ⟨.polynomial 54, [43, 70, 7, 81, 90, 5, 61], ⟨79, true, (47149/500000)⟩⟩, ⟨.polynomial 23, [5, 0, 6], ⟨49, true, (506551/1000000)⟩⟩]
def state57 : List Endpoint := [⟨49, true, (506551/1000000)⟩, ⟨79, true, (47149/500000)⟩, ⟨127, true, (165819/1000000)⟩, ⟨146, true, (126471/1000000)⟩, ⟨256, true, (35673/250000)⟩, ⟨26, true, (212819/1000000)⟩, ⟨47, true, (283107/1000000)⟩, ⟨479, true, (64573/500000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨49, true, (506551/1000000)⟩, ⟨79, true, (47149/500000)⟩, ⟨127, true, (165819/1000000)⟩, ⟨146, true, (126471/1000000)⟩, ⟨256, true, (35673/250000)⟩, ⟨26, true, (212819/1000000)⟩, ⟨479, true, (64573/500000)⟩, ⟨456, true, (50577/500000)⟩, ⟨358, true, (29443/200000)⟩, ⟨123, true, (54439/500000)⟩, ⟨29, true, (132519/1000000)⟩, ⟨145, true, (327003/1000000)⟩, ⟨269, true, (370877/1000000)⟩, ⟨15, true, (31339/100000)⟩, ⟨34, true, (400041/1000000)⟩, ⟨457, true, (141003/1000000)⟩, ⟨37, true, (73593/200000)⟩, ⟨16, true, (160883/500000)⟩, ⟨17, true, (12739/100000)⟩, ⟨47, false, (507041/1000000)⟩, ⟨27, false, (460691/1000000)⟩, ⟨67, false, (213783/500000)⟩, ⟨149, false, (258389/500000)⟩, ⟨145, false, (258389/500000)⟩, ⟨345, false, (234793/500000)⟩, ⟨129, false, (66441568261/125000000000)⟩, ⟨249, false, (438093/500000)⟩, ⟨245, false, (1699269837/2500000000)⟩, ⟨59, false, (654288605079/1000000000000)⟩, ⟨34, false, (39852218221/50000000000)⟩, ⟨24, false, (84902106803/125000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (265207/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (241611/500000)⟩, ⟨279, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (265207/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 7, 8, 11, 14, 15, 16, 17, 18, 20, 21, 24, 25, 27, 28, 29, 31, 58, 59, 60, 61, 62, 64, 65, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.polynomial 44, [26, 44, 6], ⟨247, false, (16351/25000)⟩⟩, ⟨.polynomial 51, [43, 40, 8], ⟨345, true, (143577/500000)⟩⟩, ⟨.polynomial 45, [18, 23], ⟨36, true, (53543/250000)⟩⟩, ⟨.polynomial 26, [16], ⟨13, true, (31339/100000)⟩⟩, ⟨.polynomial 27, [15], ⟨134, false, (672997/1000000)⟩⟩, ⟨.polynomial 28, [3], ⟨135, false, (356423/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [36, 52, 56, 11, 16, 32], ⟨269, false, (618103/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [37, 53, 57, 12, 3, 16, 2], ⟨136, false, (430883/1000000)⟩⟩]
def state58 : List Endpoint := [⟨136, false, (430883/1000000)⟩, ⟨269, false, (618103/1000000)⟩, ⟨135, false, (356423/500000)⟩, ⟨134, false, (672997/1000000)⟩, ⟨13, true, (31339/100000)⟩, ⟨36, true, (53543/250000)⟩, ⟨345, true, (143577/500000)⟩, ⟨247, false, (16351/25000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [38, 54, 58, 13, 8, 53], ⟨469, true, (82191/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [39, 55, 59, 14, 27, 11, 46], ⟨167, true, (107679/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [39, 52, 60, 7, 23, 50, 21], ⟨156, true, (34237/100000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [39, 45, 12, 60, 16, 15, 23], ⟨267, true, (185093/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [40, 46, 13, 61, 62, 19, 3], ⟨467, true, (104321/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [40, 20, 17, 59, 60, 54, 21], ⟨368, true, (100417/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,7, false⟩, [13, 1, 2, 60, 34, 33], ⟨67, false, (427551/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 1,9, false⟩, [41, 6, 27, 61, 40, 37], ⟨169, false, (46887/100000)⟩⟩]
def state59 : List Endpoint := [⟨169, false, (46887/100000)⟩, ⟨67, false, (427551/1000000)⟩, ⟨368, true, (100417/1000000)⟩, ⟨467, true, (104321/1000000)⟩, ⟨267, true, (185093/1000000)⟩, ⟨156, true, (34237/100000)⟩, ⟨167, true, (107679/1000000)⟩, ⟨469, true, (82191/500000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [9, 47, 60, 4, 68, 33, 64], ⟨17, true, (6371/50000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,9, false⟩, [10, 48, 61, 5, 62, 8], ⟨479, true, (2018/15625)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [41, 53, 55, 33, 32, 69, 14], ⟨37, true, (368039/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [42, 54, 56, 34, 43, 14], ⟨347, false, (257639/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [4, 51, 53, 10, 31, 27, 58], ⟨457, true, (141031/1000000)⟩⟩, ⟨.polynomial 1, [18, 71, 63], ⟨34, true, (100043/250000)⟩⟩, ⟨.polynomial 31, [71, 5, 57], ⟨15, true, (15671/50000)⟩⟩, ⟨.polynomial 33, [2, 60, 58], ⟨145, true, (327031/1000000)⟩⟩]
def state60 : List Endpoint := [⟨145, true, (327031/1000000)⟩, ⟨15, true, (15671/50000)⟩, ⟨34, true, (100043/250000)⟩, ⟨457, true, (141031/1000000)⟩, ⟨347, false, (257639/500000)⟩, ⟨37, true, (368039/1000000)⟩, ⟨479, true, (2018/15625)⟩, ⟨17, true, (6371/50000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def kept61 : List Endpoint := [⟨145, true, (327031/1000000)⟩, ⟨15, true, (15671/50000)⟩, ⟨34, true, (100043/250000)⟩, ⟨347, false, (257639/500000)⟩, ⟨37, true, (368039/1000000)⟩, ⟨479, true, (2018/15625)⟩, ⟨17, true, (6371/50000)⟩, ⟨67, false, (427551/1000000)⟩, ⟨368, true, (100417/1000000)⟩, ⟨467, true, (104321/1000000)⟩, ⟨156, true, (34237/100000)⟩, ⟨136, false, (430883/1000000)⟩, ⟨135, false, (356423/500000)⟩, ⟨13, true, (31339/100000)⟩, ⟨345, true, (143577/500000)⟩, ⟨146, true, (126471/1000000)⟩, ⟨345, false, (234793/500000)⟩, ⟨34, false, (39852218221/50000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (265207/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (241611/500000)⟩, ⟨279, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked61 : references state60 [0, 1, 2, 4, 5, 6, 7, 9, 10, 11, 13, 16, 18, 20, 22, 27, 48, 53, 56, 57, 58, 60, 61, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 76, 77] = some kept61 := by decide +kernel

def steps61 : List Step := [⟨.polynomial 34, [22, 5, 19], ⟨149, true, (19697/62500)⟩⟩, ⟨.polynomial 46, [10, 22, 19], ⟨478, true, (290321/1000000)⟩⟩, ⟨.polynomial 39, [15, 2, 3, 29, 14], ⟨14, true, (356233/1000000)⟩⟩, ⟨.polynomial 50, [29, 13, 26, 18, 14], ⟨456, true, (12649/125000)⟩⟩, ⟨.polynomial 41, [18, 10, 4, 8, 31, 36, 16], ⟨47, true, (56643/200000)⟩⟩, ⟨.polynomial 59, [7, 23, 0, 13, 9, 26, 8], ⟨68, true, (193843/1000000)⟩⟩, ⟨.polynomial 60, [39, 0, 27], ⟨48, true, (379843/1000000)⟩⟩, ⟨.polynomial 45, [11, 14], ⟨36, true, (214221/1000000)⟩⟩]
def state61 : List Endpoint := [⟨36, true, (214221/1000000)⟩, ⟨48, true, (379843/1000000)⟩, ⟨68, true, (193843/1000000)⟩, ⟨47, true, (56643/200000)⟩, ⟨456, true, (12649/125000)⟩, ⟨14, true, (356233/1000000)⟩, ⟨478, true, (290321/1000000)⟩, ⟨149, true, (19697/62500)⟩] ++ kept61
theorem checked61 : replayWithCorners facts clauses kept61 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 26, [9], ⟨13, true, (15671/50000)⟩⟩, ⟨.polynomial 27, [9], ⟨134, false, (672969/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [27, 36, 43, 2, 11, 34, 10], ⟨156, true, (342397/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [27, 7, 34, 37, 2, 8, 12], ⟨16, true, (160949/500000)⟩⟩]
def state62 : List Endpoint := [⟨16, true, (160949/500000)⟩, ⟨156, true, (342397/1000000)⟩, ⟨134, false, (672969/1000000)⟩, ⟨13, true, (15671/50000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-15671/50000),[])]
def factor2 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-379843/1000000),[])]
def factor3 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-347/500),[])]
def factor4 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor5 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((672969/1000000),[])]
def factor6 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-19697/62500),[])]
def factor7 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-160949/500000),[])]
def factor8 : Polynomial := [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6]), ((-342397/1000000),[])]
def factor9 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-290321/1000000),[])]
def factor10 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-193843/1000000),[])]
def factor14 : Polynomial := [(1,[5]),(-1,[3])]
def factor15 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
namespace CoordinateRelation20
def rel : Relation := Relation.quad (0,5,9,1) [7] false
end CoordinateRelation20
def factor20 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[5, 12]), ((-449/1000),[])]
namespace CoordinateRelation21
def rel : Relation := Relation.quad (4,5,1,6) [7] false
end CoordinateRelation21
def factor21 : Polynomial := [(1,[4, 5]), (-1,[3, 4]), ((551/1000),[]), (-1,[7]), (-1,[5, 6]), (1,[3, 6])]
namespace CoordinateRelation22
def rel : Relation := Relation.quad (4,5,1,8) [6, 7] false
end CoordinateRelation22
def factor22 : Polynomial := [(1,[4, 5]), (-1,[3, 4]), ((32/125),[]), (-1,[11]), (-1,[5, 10]), (1,[3, 10])]
namespace CoordinateRelation23
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation23
def factor23 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
def factor24 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor27 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[2]),(-1,[4])]
def factor29 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state62, e.Holds (areaVars W)) :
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
  · have he := hb (⟨13, true, (15671/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((15671/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (379843/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((379843/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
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
  · have he := hb (⟨134, false, (672969/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((672969/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (19697/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((19697/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (160949/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((160949/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨156, true, (342397/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,6) true hs (by decide) (by decide +kernel)
    change (((342397/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,6)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (290321/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((290321/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (193843/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((193843/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,5,9,1) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation20.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation20.rel.index facts true).getD [] = (CoordinateRelation20.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation20.rel.terms) hs (by decide +kernel) hr
    unfold factor20
    norm_num [CoordinateRelation20.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (4,5,1,6) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation21.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation21.rel.index facts true).getD [] = (CoordinateRelation21.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation21.rel.terms) hs (by decide +kernel) hr
    unfold factor21
    norm_num [CoordinateRelation21.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (4,5,1,8) [6, 7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation22.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation22.rel.index facts true).getD [] = (CoordinateRelation22.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation22.rel.terms) hs (by decide +kernel) hr
    unfold factor22
    norm_num [CoordinateRelation22.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation23.terms (by simpa [CoordinateRelation23.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation23.terms) hs (by decide +kernel) hr
    unfold factor23
    norm_num [CoordinateRelation23.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := hb (⟨468, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((15751/125000),(459417/1000000)), ((12827/100000),(546159/1000000)), ((133899/250000),(865929/1000000)), ((505103/1000000),(819669/1000000)), ((133899/250000),(865929/1000000)), ((505103/1000000),(425519/500000)), ((627851/1000000),(21711/25000)), ((319819/1000000),(327851/500000)), ((10683/50000),(120749/200000)), ((597459/1000000),(27313/31250)), ((2249/3125),1), ((15751/125000),(201043/500000)), ((12827/100000),(480407/1000000)), ((819543/1000000),1)]

def box0 : Box := [((124451/1000000),(116717/250000)), ((61907/500000),(280117/500000)), ((265207/500000),(174219/200000)), ((504287/1000000),(168009/200000)), ((265207/500000),(174219/200000)), ((484251/1000000),(106869/125000)), ((96127/200000),(220/251)), ((35937/125000),(351709/500000)), ((24597/125000),(613783/1000000)), ((288043/500000),(218889/250000)), ((354719/500000),1), ((31111/250000),(426311/1000000)), ((61907/500000),(485089/1000000)), ((801883/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(124451/1000000)⟩, ⟨1,5,true,(484251/1000000)⟩, ⟨2,3,true,(504287/1000000)⟩, ⟨3,12,false,(485089/1000000)⟩, ⟨4,10,true,(354719/500000)⟩, ⟨5,3,false,(168009/200000)⟩, ⟨6,5,false,(106869/125000)⟩, ⟨6,13,true,(801883/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmmpmppmp.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((124451/1000000),(116717/250000)), ((61907/500000),(280117/500000)), ((265207/500000),(174219/200000)), ((504287/1000000),(168009/200000)), ((265207/500000),(174219/200000)), ((504287/1000000),(106869/125000)), ((311707/500000),(220/251)), ((63409/200000),(686119/1000000)), ((99847/500000),(608717/1000000)), ((293591/500000),(218889/250000)), ((354719/500000),1), ((31111/250000),(426311/1000000)), ((61907/500000),(485089/1000000)), ((801883/1000000),1)]
def cutGroup1 : List Cut := [⟨7,5,true,(491707/1000000)⟩, ⟨8,7,false,(686119/1000000)⟩, ⟨9,8,false,(608717/1000000)⟩, ⟨10,9,true,(293591/500000)⟩, ⟨11,8,true,(99847/500000)⟩, ⟨12,6,true,(311707/500000)⟩, ⟨13,7,true,(63409/200000)⟩, ⟨14,5,true,(504287/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((124451/1000000),(115677/250000)), ((127309/1000000),(557167/1000000)), ((265207/500000),(21751/25000)), ((504287/1000000),(168009/200000)), ((533911/1000000),(21751/25000)), ((504287/1000000),(106869/125000)), ((311707/500000),(220/251)), ((63409/200000),(26641/40000)), ((99847/500000),(608717/1000000)), ((293591/500000),(218889/250000)), ((354719/500000),1), ((31111/250000),(426311/1000000)), ((127309/1000000),(485089/1000000)), ((801883/1000000),1)]
def cutGroup2 : List Cut := [⟨15,2,false,(21751/25000)⟩, ⟨16,4,false,(21751/25000)⟩, ⟨17,12,true,(127309/1000000)⟩, ⟨18,1,true,(127309/1000000)⟩, ⟨19,1,false,(557167/1000000)⟩, ⟨20,0,false,(115677/250000)⟩, ⟨20,4,true,(533911/1000000)⟩, ⟨21,7,false,(26641/40000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((125213/1000000),(115677/250000)), ((63721/500000),(557167/1000000)), ((533911/1000000),(108737/125000)), ((504287/1000000),(168009/200000)), ((533911/1000000),(21751/25000)), ((504287/1000000),(106869/125000)), ((311707/500000),(220/251)), ((63409/200000),(26641/40000)), ((99847/500000),(608717/1000000)), ((293591/500000),(218889/250000)), ((354719/500000),1), ((25047/200000),(206247/500000)), ((63721/500000),(481523/1000000)), ((801883/1000000),1)]
def cutGroup3 : List Cut := [⟨22,11,false,(206247/500000)⟩, ⟨23,2,true,(533911/1000000)⟩, ⟨0,0,true,(125213/1000000)⟩, ⟨24,1,true,(63721/500000)⟩, ⟨25,12,true,(63721/500000)⟩, ⟨26,11,true,(25047/200000)⟩, ⟨3,12,false,(481523/1000000)⟩, ⟨4,2,false,(108737/125000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((125213/1000000),(115677/250000)), ((63721/500000),(557167/1000000)), ((533911/1000000),(108737/125000)), ((504287/1000000),(12816/15625)), ((533911/1000000),(21751/25000)), ((504287/1000000),(42627/50000)), ((311707/500000),(220/251)), ((63409/200000),(26641/40000)), ((2649/12500),(151257/250000)), ((597287/1000000),(174953/200000)), ((89263/125000),1), ((25047/200000),(206247/500000)), ((63721/500000),(481523/1000000)), ((819439/1000000),1)]
def cutGroup4 : List Cut := [⟨4,10,true,(89263/125000)⟩, ⟨5,3,false,(12816/15625)⟩, ⟨6,5,false,(42627/50000)⟩, ⟨6,13,true,(819439/1000000)⟩, ⟨9,8,false,(151257/250000)⟩, ⟨27,9,false,(174953/200000)⟩, ⟨10,9,true,(597287/1000000)⟩, ⟨11,8,true,(2649/12500)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((6263/50000),(115677/250000)), ((63721/500000),(557167/1000000)), ((533911/1000000),(866181/1000000)), ((504287/1000000),(12816/15625)), ((533911/1000000),(866181/1000000)), ((504287/1000000),(42627/50000)), ((626911/1000000),(220/251)), ((319069/1000000),(26641/40000)), ((2649/12500),(151257/250000)), ((597287/1000000),(174953/200000)), ((89263/125000),1), ((6263/50000),(206247/500000)), ((127873/1000000),(481523/1000000)), ((819439/1000000),1)]
def cutGroup5 : List Cut := [⟨12,6,true,(626911/1000000)⟩, ⟨13,7,true,(319069/1000000)⟩, ⟨28,4,false,(108737/125000)⟩, ⟨29,0,true,(6263/50000)⟩, ⟨30,11,true,(6263/50000)⟩, ⟨15,2,false,(866181/1000000)⟩, ⟨16,4,false,(866181/1000000)⟩, ⟨17,12,true,(127873/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((125963/1000000),(57483/125000)), ((127873/1000000),(273233/500000)), ((534851/1000000),(866181/1000000)), ((504287/1000000),(12816/15625)), ((534851/1000000),(866181/1000000)), ((504287/1000000),(42627/50000)), ((626911/1000000),(220/251)), ((319069/1000000),(329469/500000)), ((2649/12500),(151257/250000)), ((597287/1000000),(174953/200000)), ((89263/125000),1), ((6263/50000),(201479/500000)), ((127873/1000000),(481523/1000000)), ((819439/1000000),1)]
def cutGroup6 : List Cut := [⟨18,1,true,(127873/1000000)⟩, ⟨19,1,false,(273233/500000)⟩, ⟨20,0,false,(57483/125000)⟩, ⟨20,4,true,(534851/1000000)⟩, ⟨21,7,false,(329469/500000)⟩, ⟨22,11,false,(201479/500000)⟩, ⟨23,2,true,(534851/1000000)⟩, ⟨0,0,true,(125963/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((125963/1000000),(57483/125000)), ((127997/1000000),(273233/500000)), ((534851/1000000),(866041/1000000)), ((505103/1000000),(819669/1000000)), ((534851/1000000),(866181/1000000)), ((504287/1000000),(42627/50000)), ((626911/1000000),(220/251)), ((319069/1000000),(329469/500000)), ((2649/12500),(151257/250000)), ((597287/1000000),(174953/200000)), ((2249/3125),1), ((3937/31250),(201479/500000)), ((127997/1000000),(480407/1000000)), ((819439/1000000),1)]
def cutGroup7 : List Cut := [⟨24,1,true,(127997/1000000)⟩, ⟨2,3,true,(505103/1000000)⟩, ⟨25,12,true,(127997/1000000)⟩, ⟨26,11,true,(3937/31250)⟩, ⟨3,12,false,(480407/1000000)⟩, ⟨4,2,false,(866041/1000000)⟩, ⟨4,10,true,(2249/3125)⟩, ⟨5,3,false,(819669/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((125963/1000000),(57483/125000)), ((127997/1000000),(273233/500000)), ((534851/1000000),(866041/1000000)), ((505103/1000000),(819669/1000000)), ((534851/1000000),(866181/1000000)), ((504287/1000000),(425519/500000)), ((627851/1000000),(21711/25000)), ((319069/1000000),(329469/500000)), ((10683/50000),(120749/200000)), ((597459/1000000),(27313/31250)), ((2249/3125),1), ((3937/31250),(201479/500000)), ((127997/1000000),(480407/1000000)), ((819543/1000000),1)]
def cutGroup8 : List Cut := [⟨6,5,false,(425519/500000)⟩, ⟨6,13,true,(819543/1000000)⟩, ⟨31,6,false,(21711/25000)⟩, ⟨9,8,false,(120749/200000)⟩, ⟨27,9,false,(27313/31250)⟩, ⟨10,9,true,(597459/1000000)⟩, ⟨11,8,true,(10683/50000)⟩, ⟨12,6,true,(627851/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((15751/125000),(57483/125000)), ((127997/1000000),(273233/500000)), ((534851/1000000),(865929/1000000)), ((505103/1000000),(819669/1000000)), ((534851/1000000),(865929/1000000)), ((505103/1000000),(425519/500000)), ((627851/1000000),(21711/25000)), ((319819/1000000),(329469/500000)), ((10683/50000),(120749/200000)), ((597459/1000000),(27313/31250)), ((2249/3125),1), ((15751/125000),(201479/500000)), ((12827/100000),(480407/1000000)), ((819543/1000000),1)]
def cutGroup9 : List Cut := [⟨13,7,true,(319819/1000000)⟩, ⟨14,5,true,(505103/1000000)⟩, ⟨28,4,false,(866041/1000000)⟩, ⟨29,0,true,(15751/125000)⟩, ⟨30,11,true,(15751/125000)⟩, ⟨15,2,false,(865929/1000000)⟩, ⟨16,4,false,(865929/1000000)⟩, ⟨17,12,true,(12827/100000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def cutGroup10 : List Cut := [⟨18,1,true,(12827/100000)⟩, ⟨19,1,false,(546159/1000000)⟩, ⟨20,0,false,(459417/1000000)⟩, ⟨20,4,true,(133899/250000)⟩, ⟨21,7,false,(327851/500000)⟩, ⟨22,11,false,(201043/500000)⟩, ⟨23,2,true,(133899/250000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRmmpmppmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state62, e.Holds (areaVars W)) :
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
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 6)
    (hbox : BoundsRmmpmppmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hAEP hAQS hBEP hBFP hBQS hCFP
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
  have hkept22 := retain_endpoints hstate21 retainChecked22
  have hstate22 := replayWithCorners_sound hs hx hr hkept22 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hkept27 := retain_endpoints hstate26 retainChecked27
  have hstate27 := replayWithCorners_sound hs hx hr hkept27 checked27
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
  have hkept50 := retain_endpoints hstate49 retainChecked50
  have hstate50 := replayWithCorners_sound hs hx hr hkept50 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hkept55 := retain_endpoints hstate54 retainChecked55
  have hstate55 := replayWithCorners_sound hs hx hr hkept55 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hkept58 := retain_endpoints hstate57 retainChecked58
  have hstate58 := replayWithCorners_sound hs hx hr hkept58 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hkept61 := retain_endpoints hstate60 retainChecked61
  have hstate61 := replayWithCorners_sound hs hx hr hkept61 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  exact coordinate_bounds p hbox hs hstate62


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (8,9,6) false, Bracket.fact (8,9,7) true, Bracket.fact (6,9,3) true, Bracket.fact (6,2,8) true, Bracket.fact (1,6,4) true, Bracket.fact (6,0,8) true, Bracket.fact (2,7,5) false, Bracket.fact (5,7,8) true, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,7,9) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (2,7,9) true, Bracket.fact (3,5,6) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 6)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,7,9) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (2,7,9) true :: Bracket.fact (3,5,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) true hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) false hCFP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-6702538653/40000000000))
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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-43023444813/250000000000))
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
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((3972917187/50000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-131808781231/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-5579770401/50000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-26218163259/200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-215934899497/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-43338326019/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,1,7) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,6,9) true) := by
    apply Bracket.fact_intro (2,6,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((-21994711411/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,6,9) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-80517158743/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,7,8) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((68149/1000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (3,5,7) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((4546255269/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (5,7,8) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  let tb17 := (Bracket.fact (6,9,3) true) :: (Bracket.fact (6,2,8) true) :: (Bracket.fact (1,6,4) true) :: (Bracket.fact (6,0,8) true) :: (Bracket.fact (2,7,5) false) :: tb12
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨3, .hull 5, .central false, .hull 4, false, true⟩, ⟨4, .central false, .hull 3, .hull 4, false, true⟩, ⟨3, .hull 6, .central false, .hull 4, false, true⟩, ⟨2, .hull 4, .central false, .hull 3, false, true⟩]) ht12 (by rfl)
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
  exact ht19

def seeds : List Endpoint := [⟨189, false, (135403378333/200000000000)⟩, ⟨489, false, (13104709789/20000000000)⟩, ⟨149, false, (494897/1000000)⟩, ⟨148, false, (2195169869/3125000000)⟩, ⟨458, false, (93172332241/250000000000)⟩, ⟨145, false, (494897/1000000)⟩, ⟨135, false, (865929/1000000)⟩, ⟨349, false, (399138247547/500000000000)⟩, ⟨345, false, (116101/250000)⟩, ⟨129, false, (64118433443/125000000000)⟩, ⟨259, false, (737659/1000000)⟩, ⟨249, false, (87173/100000)⟩, ⟨124, false, (84701429837/100000000000)⟩, ⟨245, false, (332994207711/500000000000)⟩, ⟨59, false, (80588508091/125000000000)⟩, ⟨49, false, (16507309687/20000000000)⟩, ⟨38, false, (107177686431/250000000000)⟩, ⟨36, false, (113788994649/200000000000)⟩, ⟨35, false, (865929/1000000)⟩, ⟨34, false, (192842413527/250000000000)⟩, ⟨29, false, (4202138453/7812500000)⟩, ⟨28, false, (45206315263/100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (164042968017/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (133899/250000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (505103/1000000)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (279/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (505103/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨78, true, (5579770401/50000000000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (6702538653/40000000000)⟩, ⟨35, true, (133899/250000)⟩, ⟨29, true, (10512278061/100000000000)⟩, ⟨26, true, (51987192889/500000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (135403378333/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 8 9 true
              [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12])] ((135403378333/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,8,9) false (13104709789/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((13104709789/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (494897/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((494897/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (2195169869/3125000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((2195169869/3125000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,8) true (93172332241/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 8 true
              [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), (1,[]), (1,[3, 10])] ((93172332241/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (494897/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((494897/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (865929/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((865929/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (399138247547/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((399138247547/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (116101/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((116101/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (64118433443/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((64118433443/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (737659/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((737659/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (87173/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((87173/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (84701429837/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((84701429837/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (332994207711/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((332994207711/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (80588508091/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((80588508091/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (16507309687/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((16507309687/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (107177686431/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((107177686431/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,6) true (113788994649/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 true
              [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6])] ((113788994649/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (865929/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((865929/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (192842413527/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((192842413527/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (4202138453/7812500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((4202138453/7812500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (45206315263/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((45206315263/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,2,4) true (164042968017/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((164042968017/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (133899/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-133899/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (505103/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-505103/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (505103/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-505103/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,7,8) false (5579770401/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 8 true
              [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-5579770401/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,6) true (6702538653/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
              [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-6702538653/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (133899/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-133899/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,9) true (10512278061/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 false
              [(-1,[1, 13]), (1,[0, 1]), (-1,[0, 12])] ((-10512278061/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,6) true (51987192889/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 6 false
              [(-1,[1, 7]), (1,[0, 1]), (-1,[0, 6])] ((-51987192889/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (0,8,9) 7
def clause : Clause := [[(1,[89]), (-1,[78]), (-1,[789]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,0,3,4,9⟩
def clause : Clause := [[(-1,[23, 249]), (1,[24, 239]), (-1,[29, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,2,4,8⟩
def clause : Clause := [[(-1,[23, 348]), (-1,[34, 238]), (1,[38, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,0,4,5,6⟩
def clause : Clause := [[(-1,[34, 356]), (-1,[35, 346]), (1,[36, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,0,5,6,8⟩
def clause : Clause := [[(-1,[35, 368]), (1,[36, 358]), (-1,[38, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨4,0,2,6,9⟩
def clause : Clause := [[(1,[24, 469]), (-1,[46, 249]), (-1,[49, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨4,2,3,8,9⟩
def clause : Clause := [[(-1,[234, 489]), (1,[248, 349]), (-1,[249, 348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨5,0,3,4,1⟩
def clause : Clause := [[(-1,[35, 145]), (1,[45, 135]), (-1,[15, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(-1,[134, 157]), (-1,[135, 147]), (1,[137, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨9,0,2,4,1⟩
def clause : Clause := [[(-1,[29, 149]), (1,[49, 129]), (-1,[19, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨9,0,4,5,8⟩
def clause : Clause := [[(1,[49, 589]), (-1,[59, 489]), (-1,[89, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨9,2,4,6,7⟩
def clause : Clause := [[(-1,[249, 679]), (1,[269, 479]), (-1,[279, 469])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 5 0 2 4 6
def clause : Clause := [[(-1,[24, 356]), (-1,[246, 35]), (-1,[46, 235]), (1,[26, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 4 1 2 6 7 9
def clause : Clause := [[(1,[267, 149]), (-1,[679, 124]), (-1,[279, 146]), (-1,[269, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(-1,[35, 147]), (1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 4 9 2 3 5 6
def clause : Clause := [[(-1,[235, 469]), (-1,[356, 249]), (1,[256, 349]), (-1,[236, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 5 7 0 2 4 9
def clause : Clause := [[(-1,[24, 579]), (-1,[249, 57]), (1,[49, 257]), (-1,[29, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 8 9 4 5 1 7
def clause : Clause := [[(-1,[145, 789]), (-1,[157, 489]), (-1,[147, 589]), (1,[457, 189])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (-1,[279]), (1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C30

namespace C31
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C31

namespace C32
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C32

namespace C33
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C33

namespace C34
def terms : SignedPoly := earSupportTerms (2,0,1,9,4) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C34

namespace C35
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.plucker ⟨0,3,4,5,1⟩
def clause : Clause := [[(-1,[34, 15]), (1,[35, 14]), (-1,[13, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.plucker ⟨2,0,3,4,8⟩
def clause : Clause := [[(-1,[23, 248]), (-1,[24, 238]), (1,[28, 234])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.plucker ⟨3,0,4,1,8⟩
def clause : Clause := [[(1,[34, 138]), (-1,[13, 348]), (-1,[38, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.plucker ⟨3,5,1,6,8⟩
def clause : Clause := [[(-1,[135, 368]), (-1,[356, 138]), (1,[358, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.plucker ⟨4,0,2,1,6⟩
def clause : Clause := [[(1,[24, 146]), (-1,[14, 246]), (-1,[46, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [[(-1,[13, 145]), (1,[14, 135]), (-1,[15, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.plucker ⟨7,0,3,5,1⟩
def clause : Clause := [[(-1,[37, 157]), (-1,[57, 137]), (1,[17, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.six 0 7 3 4 5 1
def clause : Clause := [[(-1,[345, 17]), (-1,[145, 37]), (1,[135, 47]), (-1,[134, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.six 4 1 2 3 5 6
def clause : Clause := [[(-1,[235, 146]), (-1,[356, 124]), (1,[256, 134]), (-1,[236, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.six 6 8 0 3 4 7
def clause : Clause := [[(-1,[34, 678]), (1,[347, 68]), (-1,[47, 368]), (-1,[37, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C52

namespace C53
def rel : Relation := Relation.supportPent (0,3,8,6,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C53

namespace C54
def rel : Relation := Relation.fan (3,4,5) 6
def clause : Clause := [[(1,[345]), (-1,[346]), (-1,[456]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨3,0,2,5,1⟩
def clause : Clause := [[(-1,[23, 135]), (1,[35, 123]), (-1,[13, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨3,0,5,1,8⟩
def clause : Clause := [[(1,[35, 138]), (-1,[13, 358]), (-1,[38, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨3,2,5,1,6⟩
def clause : Clause := [[(1,[235, 136]), (-1,[123, 356]), (-1,[236, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨6,0,4,1,9⟩
def clause : Clause := [[(-1,[46, 169]), (-1,[16, 469]), (1,[69, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨6,3,4,5,1⟩
def clause : Clause := [[(-1,[346, 156]), (-1,[356, 146]), (1,[136, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 4 6 0 3 5 1
def clause : Clause := [[(1,[35, 146]), (-1,[135, 46]), (-1,[15, 346]), (-1,[13, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 7 9 0 2 1 6
def clause : Clause := [[(-1,[12, 679]), (1,[126, 79]), (-1,[16, 279]), (-1,[26, 179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (3,4,5,6)
def clause : Clause := [[(1,[345]), (-1,[356]), (-1,[346]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (2,6,9) 7
def clause : Clause := [[(1,[269]), (-1,[267]), (-1,[679]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨6,0,2,1,9⟩
def clause : Clause := [[(-1,[26, 169]), (-1,[16, 269]), (1,[69, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.six 1 7 0 2 4 9
def clause : Clause := [[(-1,[24, 179]), (-1,[249, 17]), (1,[49, 127]), (-1,[29, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 0 4 2 6 7 9
def clause : Clause := [[(1,[267, 49]), (-1,[679, 24]), (-1,[279, 46]), (-1,[269, 47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def terms : SignedPoly := earSupportTerms (2,0,1,5,4) false (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C69

namespace C70
def rel : Relation := Relation.fan (4,7,8) 6
def clause : Clause := [[(1,[478]), (-1,[467]), (-1,[678]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    signed_clause hs C30.terms (by simpa [C30.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C31.terms (by simpa [C31.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C32.terms (by
      have h := p.upper_area.1
      norm_num [C32.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C33.terms (by
      have h := p.upper_area.2
      norm_num [C33.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 2 0 1 9 4 false (38/125) (38/125) (66/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,0,1) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,0,1) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,1,9) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,9,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,9,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,3,8,6,7) true (by decide +kernel) (by decide +kernel),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    ear_support_clause hs 2 0 1 5 4 false (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,0,1) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,0,1) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,1,5) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,1,5) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [72, 67, 54], ⟨24, true, (144987/500000)⟩⟩, ⟨.polynomial 0, [24, 68, 55], ⟨26, false, (117543/250000)⟩⟩, ⟨.polynomial 1, [71, 69, 49], ⟨34, true, (353563/1000000)⟩⟩, ⟨.polynomial 2, [63, 62, 27], ⟨89, true, (59519/200000)⟩⟩, ⟨.polynomial 3, [15, 58, 36], ⟨269, false, (68573/100000)⟩⟩, ⟨.polynomial 4, [79, 70, 78, 75, 27], ⟨13, true, (109793/1000000)⟩⟩, ⟨.polynomial 5, [80, 59, 77, 64, 29], ⟨239, true, (5663/50000)⟩⟩, ⟨.polynomial 6, [6, 59, 80, 60, 19], ⟨29, true, (108037/1000000)⟩⟩]
def state0 : List Endpoint := [⟨29, true, (108037/1000000)⟩, ⟨239, true, (5663/50000)⟩, ⟨13, true, (109793/1000000)⟩, ⟨269, false, (68573/100000)⟩, ⟨89, true, (59519/200000)⟩, ⟨34, true, (353563/1000000)⟩, ⟨26, false, (117543/250000)⟩, ⟨24, true, (144987/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [82, 53, 5, 64, 24], ⟨234, true, (12109/125000)⟩⟩, ⟨.polynomial 8, [83, 51, 79, 65, 25], ⟨235, true, (136361/1000000)⟩⟩, ⟨.polynomial 9, [7, 53, 80, 57, 18], ⟨36, true, (8903/50000)⟩⟩, ⟨.polynomial 10, [81, 52, 79, 54, 28], ⟨358, true, (411/4000)⟩⟩, ⟨.polynomial 11, [79, 65, 78, 66, 35], ⟨469, true, (8619/62500)⟩⟩, ⟨.polynomial 12, [4, 44, 66, 58, 20], ⟨248, true, (28677/250000)⟩⟩, ⟨.polynomial 13, [84, 54, 79, 63, 20], ⟨45, true, (13123/50000)⟩⟩, ⟨.polynomial 14, [63, 45, 59, 50, 20], ⟨137, true, (39113/200000)⟩⟩]
def state1 : List Endpoint := [⟨137, true, (39113/200000)⟩, ⟨45, true, (13123/50000)⟩, ⟨248, true, (28677/250000)⟩, ⟨469, true, (8619/62500)⟩, ⟨358, true, (411/4000)⟩, ⟨36, true, (8903/50000)⟩, ⟨235, true, (136361/1000000)⟩, ⟨234, true, (12109/125000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [8, 50, 77, 69, 31], ⟨129, true, (57359/500000)⟩⟩, ⟨.polynomial 16, [80, 48, 13, 54, 32], ⟨589, true, (127843/1000000)⟩⟩, ⟨.polynomial 17, [71, 44, 68, 5, 13], ⟨479, true, (14103/125000)⟩⟩, ⟨.polynomial 18, [18, 62, 73, 89, 86, 9, 27], ⟨26, true, (192633/1000000)⟩⟩, ⟨.polynomial 19, [46, 75, 70, 56, 71, 55, 22], ⟨267, true, (164823/1000000)⟩⟩, ⟨.polynomial 20, [91, 56, 86, 67, 15, 59, 27], ⟨47, true, (159207/1000000)⟩⟩, ⟨.polynomial 21, [12, 9, 65, 75, 79, 59, 29], ⟨256, true, (57621/500000)⟩⟩, ⟨.polynomial 22, [22, 52, 76, 87, 15, 61, 38], ⟨257, true, (30761/250000)⟩⟩]
def state2 : List Endpoint := [⟨257, true, (30761/250000)⟩, ⟨256, true, (57621/500000)⟩, ⟨47, true, (159207/1000000)⟩, ⟨267, true, (164823/1000000)⟩, ⟨26, true, (192633/1000000)⟩, ⟨479, true, (14103/125000)⟩, ⟨589, true, (127843/1000000)⟩, ⟨129, true, (57359/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [64, 48, 54, 55, 59, 6, 24], ⟨457, true, (23553/250000)⟩⟩, ⟨.polynomial 24, [5, 92, 79], ⟨24, true, (378633/1000000)⟩⟩, ⟨.polynomial 25, [15, 93, 73], ⟨34, true, (18203/50000)⟩⟩, ⟨.polynomial 26, [5, 86, 8], ⟨49, true, (365031/1000000)⟩⟩, ⟨.polynomial 27, [82, 5, 67], ⟨245, true, (150621/500000)⟩⟩, ⟨.polynomial 28, [8, 79, 55], ⟨269, true, (350823/1000000)⟩⟩, ⟨.polynomial 29, [5, 65, 60], ⟨145, true, (70053/250000)⟩⟩, ⟨.polynomial 30, [22], ⟨123, true, (12109/125000)⟩⟩]
def state3 : List Endpoint := [⟨123, true, (12109/125000)⟩, ⟨145, true, (70053/250000)⟩, ⟨269, true, (350823/1000000)⟩, ⟨245, true, (150621/500000)⟩, ⟨49, true, (365031/1000000)⟩, ⟨34, true, (18203/50000)⟩, ⟨24, true, (378633/1000000)⟩, ⟨457, true, (23553/250000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨123, true, (12109/125000)⟩, ⟨145, true, (70053/250000)⟩, ⟨269, true, (350823/1000000)⟩, ⟨245, true, (150621/500000)⟩, ⟨49, true, (365031/1000000)⟩, ⟨34, true, (18203/50000)⟩, ⟨24, true, (378633/1000000)⟩, ⟨257, true, (30761/250000)⟩, ⟨256, true, (57621/500000)⟩, ⟨47, true, (159207/1000000)⟩, ⟨267, true, (164823/1000000)⟩, ⟨26, true, (192633/1000000)⟩, ⟨129, true, (57359/500000)⟩, ⟨137, true, (39113/200000)⟩, ⟨45, true, (13123/50000)⟩, ⟨248, true, (28677/250000)⟩, ⟨358, true, (411/4000)⟩, ⟨36, true, (8903/50000)⟩, ⟨234, true, (12109/125000)⟩, ⟨29, true, (108037/1000000)⟩, ⟨239, true, (5663/50000)⟩, ⟨26, false, (117543/250000)⟩, ⟨489, false, (13104709789/20000000000)⟩, ⟨149, false, (494897/1000000)⟩, ⟨148, false, (2195169869/3125000000)⟩, ⟨458, false, (93172332241/250000000000)⟩, ⟨145, false, (494897/1000000)⟩, ⟨345, false, (116101/250000)⟩, ⟨129, false, (64118433443/125000000000)⟩, ⟨259, false, (737659/1000000)⟩, ⟨249, false, (87173/100000)⟩, ⟨124, false, (84701429837/100000000000)⟩, ⟨245, false, (332994207711/500000000000)⟩, ⟨59, false, (80588508091/125000000000)⟩, ⟨49, false, (16507309687/20000000000)⟩, ⟨38, false, (107177686431/250000000000)⟩, ⟨35, false, (865929/1000000)⟩, ⟨34, false, (192842413527/250000000000)⟩, ⟨29, false, (4202138453/7812500000)⟩, ⟨28, false, (45206315263/100000000000)⟩, ⟨24, false, (164042968017/250000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (133899/250000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (505103/1000000)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (505103/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (133899/250000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 15, 16, 17, 18, 20, 21, 23, 24, 25, 30, 33, 34, 35, 36, 37, 40, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 52, 53, 55, 57, 58, 59, 60, 61, 62, 65, 67, 69, 71, 75, 76, 77, 79, 80, 81, 82, 85, 86, 87, 88, 91, 93, 94, 96, 97, 99, 100, 102, 105, 106] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [66], ⟨13, true, (279/1000)⟩⟩, ⟨.polynomial 32, [2], ⟨134, false, (179947/250000)⟩⟩, ⟨.polynomial 33, [58], ⟨135, false, (721/1000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,9, false⟩, [43, 62, 70, 14, 41, 37], ⟨69, false, (667639/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,1, false⟩, [44, 63, 71, 15, 74, 35], ⟨126, false, (593737/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [45, 64, 72, 16, 24, 35], ⟨269, false, (152329/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [46, 65, 73, 17, 5, 6, 4], ⟨136, false, (462483/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [47, 66, 74, 18, 11, 65], ⟨469, true, (150097/1000000)⟩⟩]
def state4 : List Endpoint := [⟨469, true, (150097/1000000)⟩, ⟨136, false, (462483/1000000)⟩, ⟨269, false, (152329/250000)⟩, ⟨126, false, (593737/1000000)⟩, ⟨69, false, (667639/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨134, false, (179947/250000)⟩, ⟨13, true, (279/1000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [45, 62, 75, 25, 72, 21, 56], ⟨167, true, (21073/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [42, 54, 71, 74, 76, 59, 1], ⟨467, true, (25309/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [42, 60, 18, 69, 71, 63, 26], ⟨368, true, (94361/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 1,9, false⟩, [41, 3, 13, 70, 39, 34], ⟨169, false, (5637/12500)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 0,1, true⟩, [41, 57, 69, 19, 82, 78, 75], ⟨17, true, (116449/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,2, true⟩, [7, 55, 70, 23, 34, 51], ⟨27, false, (89089/200000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,4, true⟩, [8, 56, 71, 24, 20, 81, 48], ⟨47, false, (501429/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,6, true⟩, [9, 57, 72, 25, 26, 11], ⟨67, false, (217217/500000)⟩⟩]
def state5 : List Endpoint := [⟨67, false, (217217/500000)⟩, ⟨47, false, (501429/1000000)⟩, ⟨27, false, (89089/200000)⟩, ⟨17, true, (116449/1000000)⟩, ⟨169, false, (5637/12500)⟩, ⟨368, true, (94361/1000000)⟩, ⟨467, true, (25309/250000)⟩, ⟨167, true, (21073/200000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,6,9), 7, 4,5, false⟩, [10, 58, 73, 26, 19, 66, 65], ⟨457, true, (7799/62500)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,9, false⟩, [11, 59, 74, 27, 75, 9], ⟨479, true, (64417/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [44, 64, 66, 1, 23, 87, 17], ⟨37, true, (343203/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [45, 65, 67, 2, 46, 17], ⟨347, false, (67067/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,5, true⟩, [46, 66, 68, 3, 76, 17], ⟨357, false, (198797/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 4,8, false⟩, [47, 67, 69, 4, 46, 45], ⟨478, false, (254241/500000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 0,3, false⟩, [0, 65, 69, 12, 27, 3, 90], ⟨36, true, (188337/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 6, 2,3, false⟩, [45, 64, 15, 70, 41, 84, 43], ⟨236, true, (3857/40000)⟩⟩]
def state6 : List Endpoint := [⟨236, true, (3857/40000)⟩, ⟨36, true, (188337/1000000)⟩, ⟨478, false, (254241/500000)⟩, ⟨357, false, (198797/500000)⟩, ⟨347, false, (67067/125000)⟩, ⟨37, true, (343203/1000000)⟩, ⟨479, true, (64417/500000)⟩, ⟨457, true, (7799/62500)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [12, 66, 68, 15, 25, 74, 73], ⟨457, true, (16451/125000)⟩⟩, ⟨.polynomial 34, [31, 55], ⟨29, true, (61433/500000)⟩⟩, ⟨.polynomial 1, [3, 93, 80], ⟨34, true, (374337/1000000)⟩⟩, ⟨.polynomial 35, [36, 89, 9], ⟨49, true, (381041/1000000)⟩⟩, ⟨.polynomial 36, [93, 15, 74], ⟨15, true, (302449/1000000)⟩⟩, ⟨.polynomial 37, [4, 77, 75], ⟨145, true, (39701/125000)⟩⟩, ⟨.polynomial 38, [78, 12, 74], ⟨149, true, (157417/500000)⟩⟩, ⟨.polynomial 39, [4, 2, 30, 45, 67], ⟨14, true, (215311/1000000)⟩⟩]
def state7 : List Endpoint := [⟨14, true, (215311/1000000)⟩, ⟨149, true, (157417/500000)⟩, ⟨145, true, (39701/125000)⟩, ⟨15, true, (302449/1000000)⟩, ⟨49, true, (381041/1000000)⟩, ⟨34, true, (374337/1000000)⟩, ⟨29, true, (61433/500000)⟩, ⟨457, true, (16451/125000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 40, [103, 47, 38, 93, 71], ⟨234, true, (101491/1000000)⟩⟩, ⟨.polynomial 5, [104, 91, 7, 0, 73], ⟨239, true, (23473/200000)⟩⟩, ⟨.polynomial 6, [40, 46, 104, 92, 65], ⟨29, true, (3187/25000)⟩⟩, ⟨.polynomial 8, [106, 51, 104, 96, 70], ⟨235, true, (34619/250000)⟩⟩, ⟨.polynomial 41, [35, 89, 104, 91, 73], ⟨138, true, (18907/200000)⟩⟩, ⟨.polynomial 42, [89, 26, 88, 0, 30], ⟨358, true, (4009/31250)⟩⟩, ⟨.polynomial 43, [6, 97, 105, 98, 78], ⟨146, true, (20421/200000)⟩⟩, ⟨.polynomial 11, [106, 97, 11, 98, 79], ⟨469, true, (76183/500000)⟩⟩]
def state8 : List Endpoint := [⟨469, true, (76183/500000)⟩, ⟨146, true, (20421/200000)⟩, ⟨358, true, (4009/31250)⟩, ⟨138, true, (18907/200000)⟩, ⟨235, true, (34619/250000)⟩, ⟨29, true, (3187/25000)⟩, ⟨239, true, (23473/200000)⟩, ⟨234, true, (101491/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨469, true, (76183/500000)⟩, ⟨146, true, (20421/200000)⟩, ⟨358, true, (4009/31250)⟩, ⟨235, true, (34619/250000)⟩, ⟨29, true, (3187/25000)⟩, ⟨239, true, (23473/200000)⟩, ⟨234, true, (101491/1000000)⟩, ⟨149, true, (157417/500000)⟩, ⟨145, true, (39701/125000)⟩, ⟨15, true, (302449/1000000)⟩, ⟨34, true, (374337/1000000)⟩, ⟨457, true, (16451/125000)⟩, ⟨236, true, (3857/40000)⟩, ⟨478, false, (254241/500000)⟩, ⟨357, false, (198797/500000)⟩, ⟨347, false, (67067/125000)⟩, ⟨37, true, (343203/1000000)⟩, ⟨67, false, (217217/500000)⟩, ⟨47, false, (501429/1000000)⟩, ⟨27, false, (89089/200000)⟩, ⟨368, true, (94361/1000000)⟩, ⟨269, false, (152329/250000)⟩, ⟨126, false, (593737/1000000)⟩, ⟨69, false, (667639/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨134, false, (179947/250000)⟩, ⟨13, true, (279/1000)⟩, ⟨269, true, (350823/1000000)⟩, ⟨24, true, (378633/1000000)⟩, ⟨137, true, (39113/200000)⟩, ⟨26, false, (117543/250000)⟩, ⟨489, false, (13104709789/20000000000)⟩, ⟨149, false, (494897/1000000)⟩, ⟨145, false, (494897/1000000)⟩, ⟨345, false, (116101/250000)⟩, ⟨129, false, (64118433443/125000000000)⟩, ⟨249, false, (87173/100000)⟩, ⟨124, false, (84701429837/100000000000)⟩, ⟨245, false, (332994207711/500000000000)⟩, ⟨59, false, (80588508091/125000000000)⟩, ⟨49, false, (16507309687/20000000000)⟩, ⟨35, false, (865929/1000000)⟩, ⟨34, false, (192842413527/250000000000)⟩, ⟨29, false, (4202138453/7812500000)⟩, ⟨28, false, (45206315263/100000000000)⟩, ⟨24, false, (164042968017/250000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (133899/250000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (505103/1000000)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (505103/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (133899/250000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 4, 5, 6, 7, 9, 10, 11, 13, 15, 16, 18, 19, 20, 21, 24, 25, 26, 29, 34, 35, 36, 37, 38, 39, 42, 46, 53, 61, 62, 63, 66, 67, 68, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 107, 108, 109, 110, 111] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 13, [72, 8, 9, 61, 24], ⟨45, true, (88243/250000)⟩⟩, ⟨.polynomial 44, [27, 9, 10, 61, 25], ⟨14, true, (66957/200000)⟩⟩, ⟨.polynomial 45, [18, 53, 71, 31, 16], ⟨17, true, (126021/1000000)⟩⟩, ⟨.polynomial 15, [7, 10, 71, 66, 43], ⟨129, true, (5073/40000)⟩⟩, ⟨.polynomial 17, [67, 51, 66, 4, 25], ⟨479, true, (6459/50000)⟩⟩, ⟨.polynomial 46, [66, 2, 13, 21, 65, 74, 29], ⟨47, true, (265101/1000000)⟩⟩, ⟨.polynomial 18, [34, 62, 70, 78, 76, 9, 40], ⟨26, true, (210811/1000000)⟩⟩, ⟨.polynomial 47, [10, 8, 63, 72, 19, 15, 32], ⟨256, true, (31863/250000)⟩⟩]
def state9 : List Endpoint := [⟨256, true, (31863/250000)⟩, ⟨26, true, (210811/1000000)⟩, ⟨47, true, (265101/1000000)⟩, ⟨479, true, (6459/50000)⟩, ⟨129, true, (5073/40000)⟩, ⟨17, true, (126021/1000000)⟩, ⟨14, true, (66957/200000)⟩, ⟨45, true, (88243/250000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 19, [55, 73, 70, 9, 35, 61, 40], ⟨267, true, (180031/1000000)⟩⟩, ⟨.polynomial 48, [19, 57, 3, 29, 25, 61, 24], ⟨68, true, (170997/1000000)⟩⟩, ⟨.polynomial 24, [3, 80, 74], ⟨24, true, (396811/1000000)⟩⟩, ⟨.polynomial 49, [81, 1, 63], ⟨48, true, (356997/1000000)⟩⟩, ⟨.polynomial 26, [6, 79, 7], ⟨49, true, (487281/1000000)⟩⟩, ⟨.polynomial 50, [82, 10, 64], ⟨15, true, (312021/1000000)⟩⟩, ⟨.polynomial 27, [78, 6, 69], ⟨245, true, (78363/250000)⟩⟩, ⟨.polynomial 51, [51, 77, 10], ⟨247, false, (12991/20000)⟩⟩]
def state10 : List Endpoint := [⟨247, false, (12991/20000)⟩, ⟨245, true, (78363/250000)⟩, ⟨15, true, (312021/1000000)⟩, ⟨49, true, (487281/1000000)⟩, ⟨48, true, (356997/1000000)⟩, ⟨24, true, (396811/1000000)⟩, ⟨68, true, (170997/1000000)⟩, ⟨267, true, (180031/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 28, [7, 78, 63], ⟨269, true, (366031/1000000)⟩⟩, ⟨.polynomial 52, [5, 62], ⟨248, true, (32003/250000)⟩⟩, ⟨.polynomial 53, [34, 35], ⟨36, true, (12341/62500)⟩⟩, ⟨.polynomial 30, [25], ⟨123, true, (101491/1000000)⟩⟩, ⟨.polynomial 31, [6], ⟨13, true, (312021/1000000)⟩⟩, ⟨.polynomial 32, [29], ⟨134, false, (85299/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [67, 86, 92, 15, 26, 58], ⟨269, false, (3791/6250)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [68, 87, 93, 16, 2, 3, 1], ⟨136, false, (430353/1000000)⟩⟩]
def state11 : List Endpoint := [⟨136, false, (430353/1000000)⟩, ⟨269, false, (3791/6250)⟩, ⟨134, false, (85299/125000)⟩, ⟨13, true, (312021/1000000)⟩, ⟨123, true, (101491/1000000)⟩, ⟨36, true, (12341/62500)⟩, ⟨248, true, (32003/250000)⟩, ⟨269, true, (366031/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 4,5, false⟩, [69, 88, 94, 17, 23, 9], ⟨456, true, (94453/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [70, 89, 95, 18, 12, 88], ⟨469, true, (2616/15625)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [68, 85, 96, 7, 12, 83, 34], ⟨156, true, (170203/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [69, 86, 97, 8, 24, 56, 80], ⟨167, true, (54673/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [67, 78, 95, 97, 98, 3, 2], ⟨467, true, (20789/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [67, 4, 21, 93, 95, 87, 31], ⟨368, true, (97927/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,7, false⟩, [14, 1, 21, 94, 49, 48], ⟨67, false, (210339/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 1,9, false⟩, [67, 5, 14, 95, 66, 63], ⟨169, false, (90129/200000)⟩⟩]
def state12 : List Endpoint := [⟨169, false, (90129/200000)⟩, ⟨67, false, (210339/500000)⟩, ⟨368, true, (97927/1000000)⟩, ⟨467, true, (20789/200000)⟩, ⟨167, true, (54673/500000)⟩, ⟨156, true, (170203/500000)⟩, ⟨469, true, (2616/15625)⟩, ⟨456, true, (94453/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(2,6,9), 7, 0,2, true⟩, [9, 79, 94, 23, 62, 75], ⟨27, false, (17801/40000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,4, true⟩, [10, 80, 95, 24, 22, 103, 73], ⟨47, false, (49717/100000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,9, false⟩, [11, 81, 96, 25, 97, 8], ⟨479, true, (33019/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [69, 10, 91, 94, 14, 33, 21], ⟨16, true, (316579/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [69, 87, 89, 47, 46, 108, 15], ⟨37, true, (73149/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [70, 88, 90, 48, 71, 15], ⟨347, false, (102639/200000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 6, 2,3, false⟩, [69, 84, 12, 90, 44, 104, 43], ⟨236, true, (97663/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [7, 86, 88, 11, 47, 14, 93], ⟨457, true, (34913/250000)⟩⟩]
def state13 : List Endpoint := [⟨457, true, (34913/250000)⟩, ⟨236, true, (97663/1000000)⟩, ⟨347, false, (102639/200000)⟩, ⟨37, true, (73149/200000)⟩, ⟨16, true, (316579/1000000)⟩, ⟨479, true, (33019/250000)⟩, ⟨47, false, (49717/100000)⟩, ⟨27, false, (17801/40000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨457, true, (34913/250000)⟩, ⟨236, true, (97663/1000000)⟩, ⟨347, false, (102639/200000)⟩, ⟨37, true, (73149/200000)⟩, ⟨16, true, (316579/1000000)⟩, ⟨479, true, (33019/250000)⟩, ⟨47, false, (49717/100000)⟩, ⟨27, false, (17801/40000)⟩, ⟨67, false, (210339/500000)⟩, ⟨368, true, (97927/1000000)⟩, ⟨167, true, (54673/500000)⟩, ⟨156, true, (170203/500000)⟩, ⟨456, true, (94453/1000000)⟩, ⟨136, false, (430353/1000000)⟩, ⟨269, false, (3791/6250)⟩, ⟨134, false, (85299/125000)⟩, ⟨13, true, (312021/1000000)⟩, ⟨36, true, (12341/62500)⟩, ⟨248, true, (32003/250000)⟩, ⟨269, true, (366031/1000000)⟩, ⟨15, true, (312021/1000000)⟩, ⟨24, true, (396811/1000000)⟩, ⟨47, true, (265101/1000000)⟩, ⟨129, true, (5073/40000)⟩, ⟨358, true, (4009/31250)⟩, ⟨235, true, (34619/250000)⟩, ⟨478, false, (254241/500000)⟩, ⟨357, false, (198797/500000)⟩, ⟨126, false, (593737/1000000)⟩, ⟨69, false, (667639/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨137, true, (39113/200000)⟩, ⟨26, false, (117543/250000)⟩, ⟨149, false, (494897/1000000)⟩, ⟨145, false, (494897/1000000)⟩, ⟨345, false, (116101/250000)⟩, ⟨129, false, (64118433443/125000000000)⟩, ⟨249, false, (87173/100000)⟩, ⟨124, false, (84701429837/100000000000)⟩, ⟨245, false, (332994207711/500000000000)⟩, ⟨59, false, (80588508091/125000000000)⟩, ⟨49, false, (16507309687/20000000000)⟩, ⟨35, false, (865929/1000000)⟩, ⟨34, false, (192842413527/250000000000)⟩, ⟨29, false, (4202138453/7812500000)⟩, ⟨28, false, (45206315263/100000000000)⟩, ⟨24, false, (164042968017/250000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (133899/250000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (505103/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (505103/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (133899/250000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 15, 16, 17, 18, 19, 21, 22, 23, 26, 29, 34, 36, 42, 43, 53, 54, 62, 63, 64, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 1, [17, 68, 58], ⟨34, true, (11983/31250)⟩⟩, ⟨.polynomial 35, [23, 66, 6], ⟨49, true, (490177/1000000)⟩⟩, ⟨.polynomial 54, [60, 57, 14], ⟨345, true, (280453/1000000)⟩⟩, ⟨.polynomial 37, [3, 56, 54], ⟨145, true, (81413/250000)⟩⟩, ⟨.polynomial 38, [57, 9, 53], ⟨149, true, (79519/250000)⟩⟩, ⟨.polynomial 55, [15, 54, 52], ⟨169, true, (147673/500000)⟩⟩, ⟨.polynomial 40, [78, 24, 27, 70, 51], ⟨234, true, (1687/15625)⟩⟩, ⟨.polynomial 6, [28, 30, 78, 68, 45], ⟨29, true, (67807/500000)⟩⟩]
def state14 : List Endpoint := [⟨29, true, (67807/500000)⟩, ⟨234, true, (1687/15625)⟩, ⟨169, true, (147673/500000)⟩, ⟨149, true, (79519/250000)⟩, ⟨145, true, (81413/250000)⟩, ⟨345, true, (280453/1000000)⟩, ⟨49, true, (490177/1000000)⟩, ⟨34, true, (11983/31250)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 56, [80, 64, 24, 33, 50], ⟨123, true, (107419/1000000)⟩⟩, ⟨.polynomial 57, [25, 33, 78, 65, 51], ⟨138, true, (25937/250000)⟩⟩, ⟨.polynomial 58, [1, 65, 11, 66, 23], ⟨235, true, (144759/1000000)⟩⟩, ⟨.polynomial 42, [67, 20, 66, 1, 24], ⟨358, true, (28859/200000)⟩⟩, ⟨.polynomial 11, [80, 73, 10, 74, 58], ⟨469, true, (83917/500000)⟩⟩, ⟨.polynomial 44, [29, 9, 33, 72, 43], ⟨14, true, (179759/500000)⟩⟩, ⟨.polynomial 59, [82, 8, 18, 1, 43], ⟨146, true, (120723/1000000)⟩⟩, ⟨.polynomial 60, [73, 26, 70, 0, 28], ⟨456, true, (1993/20000)⟩⟩]
def state15 : List Endpoint := [⟨456, true, (1993/20000)⟩, ⟨146, true, (120723/1000000)⟩, ⟨14, true, (179759/500000)⟩, ⟨469, true, (83917/500000)⟩, ⟨358, true, (28859/200000)⟩, ⟨235, true, (144759/1000000)⟩, ⟨138, true, (25937/250000)⟩, ⟨123, true, (107419/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 45, [19, 67, 83, 47, 43], ⟨17, true, (65647/500000)⟩⟩, ⟨.polynomial 15, [9, 12, 83, 78, 58], ⟨129, true, (6523/50000)⟩⟩, ⟨.polynomial 17, [79, 65, 78, 5, 32], ⟨479, true, (132139/1000000)⟩⟩, ⟨.polynomial 46, [16, 2, 15, 22, 78, 86, 49], ⟨47, true, (281417/1000000)⟩⟩, ⟨.polynomial 18, [41, 75, 82, 90, 88, 9, 55], ⟨26, true, (215709/1000000)⟩⟩, ⟨.polynomial 47, [10, 6, 76, 84, 22, 17, 36], ⟨256, true, (70527/500000)⟩⟩, ⟨.polynomial 19, [69, 85, 82, 7, 41, 75, 55], ⟨267, true, (186387/1000000)⟩⟩, ⟨.polynomial 61, [79, 91, 43, 81, 39, 7, 65], ⟨146, true, (6347/50000)⟩⟩]
def state16 : List Endpoint := [⟨146, true, (6347/50000)⟩, ⟨267, true, (186387/1000000)⟩, ⟨256, true, (70527/500000)⟩, ⟨26, true, (215709/1000000)⟩, ⟨47, true, (281417/1000000)⟩, ⟨479, true, (132139/1000000)⟩, ⟨129, true, (6523/50000)⟩, ⟨17, true, (65647/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 48, [23, 72, 4, 33, 27, 76, 26], ⟨68, true, (189467/1000000)⟩⟩, ⟨.polynomial 62, [96, 72, 29, 85, 4, 74, 53], ⟨79, true, (97941/1000000)⟩⟩, ⟨.polynomial 24, [5, 94, 88], ⟨24, true, (401709/1000000)⟩⟩, ⟨.polynomial 49, [95, 2, 79], ⟨48, true, (375467/1000000)⟩⟩, ⟨.polynomial 26, [8, 2, 9], ⟨49, true, (511497/1000000)⟩⟩, ⟨.polynomial 50, [96, 12, 80], ⟨15, true, (158647/500000)⟩⟩, ⟨.polynomial 51, [67, 90, 11], ⟨247, false, (646591/1000000)⟩⟩, ⟨.polynomial 28, [8, 91, 78], ⟨269, true, (372387/1000000)⟩⟩]
def state17 : List Endpoint := [⟨269, true, (372387/1000000)⟩, ⟨247, false, (646591/1000000)⟩, ⟨15, true, (158647/500000)⟩, ⟨49, true, (511497/1000000)⟩, ⟨48, true, (375467/1000000)⟩, ⟨24, true, (401709/1000000)⟩, ⟨79, true, (97941/1000000)⟩, ⟨68, true, (189467/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨269, true, (372387/1000000)⟩, ⟨247, false, (646591/1000000)⟩, ⟨15, true, (158647/500000)⟩, ⟨49, true, (511497/1000000)⟩, ⟨48, true, (375467/1000000)⟩, ⟨24, true, (401709/1000000)⟩, ⟨79, true, (97941/1000000)⟩, ⟨146, true, (6347/50000)⟩, ⟨267, true, (186387/1000000)⟩, ⟨256, true, (70527/500000)⟩, ⟨26, true, (215709/1000000)⟩, ⟨47, true, (281417/1000000)⟩, ⟨129, true, (6523/50000)⟩, ⟨17, true, (65647/500000)⟩, ⟨456, true, (1993/20000)⟩, ⟨14, true, (179759/500000)⟩, ⟨358, true, (28859/200000)⟩, ⟨235, true, (144759/1000000)⟩, ⟨29, true, (67807/500000)⟩, ⟨234, true, (1687/15625)⟩, ⟨145, true, (81413/250000)⟩, ⟨34, true, (11983/31250)⟩, ⟨457, true, (34913/250000)⟩, ⟨37, true, (73149/200000)⟩, ⟨47, false, (49717/100000)⟩, ⟨27, false, (17801/40000)⟩, ⟨67, false, (210339/500000)⟩, ⟨478, false, (254241/500000)⟩, ⟨126, false, (593737/1000000)⟩, ⟨69, false, (667639/1000000)⟩, ⟨137, true, (39113/200000)⟩, ⟨26, false, (117543/250000)⟩, ⟨149, false, (494897/1000000)⟩, ⟨145, false, (494897/1000000)⟩, ⟨345, false, (116101/250000)⟩, ⟨129, false, (64118433443/125000000000)⟩, ⟨249, false, (87173/100000)⟩, ⟨124, false, (84701429837/100000000000)⟩, ⟨245, false, (332994207711/500000000000)⟩, ⟨59, false, (80588508091/125000000000)⟩, ⟨49, false, (16507309687/20000000000)⟩, ⟨35, false, (865929/1000000)⟩, ⟨34, false, (192842413527/250000000000)⟩, ⟨29, false, (4202138453/7812500000)⟩, ⟨28, false, (45206315263/100000000000)⟩, ⟨24, false, (164042968017/250000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (133899/250000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (505103/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (505103/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (133899/250000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 14, 15, 16, 18, 20, 21, 24, 25, 28, 31, 32, 35, 38, 39, 40, 58, 60, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 63, [57, 54, 14], ⟨345, true, (5713/20000)⟩⟩, ⟨.polynomial 52, [5, 46], ⟨248, true, (26927/200000)⟩⟩, ⟨.polynomial 53, [25, 28], ⟨36, true, (215343/1000000)⟩⟩, ⟨.polynomial 30, [22], ⟨123, true, (1687/15625)⟩⟩, ⟨.polynomial 31, [6], ⟨13, true, (158647/500000)⟩⟩, ⟨.polynomial 32, [25], ⟨134, false, (168587/250000)⟩⟩, ⟨.polynomial 33, [5], ⟨135, false, (14287/20000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [52, 68, 73, 17, 25, 43], ⟨269, false, (605407/1000000)⟩⟩]
def state18 : List Endpoint := [⟨269, false, (605407/1000000)⟩, ⟨135, false, (14287/20000)⟩, ⟨134, false, (168587/250000)⟩, ⟨13, true, (158647/500000)⟩, ⟨123, true, (1687/15625)⟩, ⟨36, true, (215343/1000000)⟩, ⟨248, true, (26927/200000)⟩, ⟨345, true, (5713/20000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [53, 69, 74, 18, 3, 4, 2], ⟨136, false, (422923/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [54, 70, 75, 19, 12, 69], ⟨469, true, (21357/125000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [52, 67, 76, 7, 12, 65, 30], ⟨156, true, (172973/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [53, 68, 77, 8, 24, 41, 63], ⟨167, true, (54991/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [51, 61, 18, 77, 78, 26, 2], ⟨467, true, (105241/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [51, 27, 22, 74, 76, 69, 29], ⟨368, true, (50081/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,7, false⟩, [15, 1, 22, 75, 39, 38], ⟨67, false, (16687/40000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 1,9, false⟩, [51, 5, 15, 76, 50, 47], ⟨169, false, (225257/500000)⟩⟩]
def state19 : List Endpoint := [⟨169, false, (225257/500000)⟩, ⟨67, false, (16687/40000)⟩, ⟨368, true, (50081/500000)⟩, ⟨467, true, (105241/1000000)⟩, ⟨167, true, (54991/500000)⟩, ⟨156, true, (172973/500000)⟩, ⟨469, true, (21357/125000)⟩, ⟨136, false, (422923/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(2,6,9), 7, 0,2, true⟩, [8, 62, 75, 24, 47, 59], ⟨27, false, (27803/62500)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,4, true⟩, [9, 63, 76, 25, 22, 83, 57], ⟨47, false, (495793/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,9, false⟩, [10, 64, 77, 26, 78, 8], ⟨479, true, (26571/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [53, 33, 73, 76, 14, 34, 21], ⟨16, true, (325749/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [53, 70, 72, 42, 41, 88, 15], ⟨37, true, (370749/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [54, 71, 73, 43, 40, 38, 17], ⟨237, true, (114881/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [55, 72, 74, 44, 56, 16], ⟨347, false, (254087/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,5, true⟩, [56, 73, 75, 45, 22, 16], ⟨357, false, (392193/1000000)⟩⟩]
def state20 : List Endpoint := [⟨357, false, (392193/1000000)⟩, ⟨347, false, (254087/500000)⟩, ⟨237, true, (114881/1000000)⟩, ⟨37, true, (370749/1000000)⟩, ⟨16, true, (325749/1000000)⟩, ⟨479, true, (26571/200000)⟩, ⟨47, false, (495793/1000000)⟩, ⟨27, false, (27803/62500)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(4,7,8), 6, 2,3, false⟩, [51, 71, 75, 11, 43, 2, 87], ⟨236, true, (99739/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [9, 71, 73, 13, 45, 39, 78], ⟨457, true, (142399/1000000)⟩⟩, ⟨.polynomial 1, [23, 92, 83], ⟨34, true, (401343/1000000)⟩⟩, ⟨.polynomial 35, [38, 33, 8], ⟨49, true, (512213/1000000)⟩⟩, ⟨.polynomial 37, [2, 80, 78], ⟨145, true, (328399/1000000)⟩⟩, ⟨.polynomial 38, [81, 10, 77], ⟨149, true, (63771/200000)⟩⟩, ⟨.polynomial 40, [100, 28, 35, 93, 74], ⟨234, true, (55169/500000)⟩⟩, ⟨.polynomial 6, [36, 43, 100, 91, 68], ⟨29, true, (138071/1000000)⟩⟩]
def state21 : List Endpoint := [⟨29, true, (138071/1000000)⟩, ⟨234, true, (55169/500000)⟩, ⟨149, true, (63771/200000)⟩, ⟨145, true, (328399/1000000)⟩, ⟨49, true, (512213/1000000)⟩, ⟨34, true, (401343/1000000)⟩, ⟨457, true, (142399/1000000)⟩, ⟨236, true, (99739/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 56, [102, 87, 27, 49, 73], ⟨123, true, (22113/200000)⟩⟩, ⟨.polynomial 57, [28, 49, 100, 88, 74], ⟨138, true, (22079/200000)⟩⟩, ⟨.polynomial 58, [1, 88, 9, 89, 25], ⟨235, true, (4707/31250)⟩⟩, ⟨.polynomial 42, [90, 21, 89, 1, 26], ⟨358, true, (75561/500000)⟩⟩, ⟨.polynomial 11, [102, 96, 8, 97, 81], ⟨469, true, (170957/1000000)⟩⟩, ⟨.polynomial 44, [32, 8, 39, 95, 30], ⟨14, true, (370217/1000000)⟩⟩, ⟨.polynomial 60, [95, 27, 92, 45, 29], ⟨456, true, (51993/500000)⟩⟩, ⟨.polynomial 45, [18, 89, 104, 69, 15], ⟨17, true, (8393/62500)⟩⟩]
def state22 : List Endpoint := [⟨17, true, (8393/62500)⟩, ⟨456, true, (51993/500000)⟩, ⟨14, true, (370217/1000000)⟩, ⟨469, true, (170957/1000000)⟩, ⟨358, true, (75561/500000)⟩, ⟨235, true, (4707/31250)⟩, ⟨138, true, (22079/200000)⟩, ⟨123, true, (22113/200000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨17, true, (8393/62500)⟩, ⟨456, true, (51993/500000)⟩, ⟨14, true, (370217/1000000)⟩, ⟨469, true, (170957/1000000)⟩, ⟨358, true, (75561/500000)⟩, ⟨235, true, (4707/31250)⟩, ⟨123, true, (22113/200000)⟩, ⟨29, true, (138071/1000000)⟩, ⟨234, true, (55169/500000)⟩, ⟨149, true, (63771/200000)⟩, ⟨145, true, (328399/1000000)⟩, ⟨34, true, (401343/1000000)⟩, ⟨457, true, (142399/1000000)⟩, ⟨236, true, (99739/1000000)⟩, ⟨347, false, (254087/500000)⟩, ⟨37, true, (370749/1000000)⟩, ⟨16, true, (325749/1000000)⟩, ⟨47, false, (495793/1000000)⟩, ⟨27, false, (27803/62500)⟩, ⟨67, false, (16687/40000)⟩, ⟨368, true, (50081/500000)⟩, ⟨269, false, (605407/1000000)⟩, ⟨135, false, (14287/20000)⟩, ⟨134, false, (168587/250000)⟩, ⟨13, true, (158647/500000)⟩, ⟨345, true, (5713/20000)⟩, ⟨269, true, (372387/1000000)⟩, ⟨15, true, (158647/500000)⟩, ⟨24, true, (401709/1000000)⟩, ⟨146, true, (6347/50000)⟩, ⟨478, false, (254241/500000)⟩, ⟨126, false, (593737/1000000)⟩, ⟨69, false, (667639/1000000)⟩, ⟨137, true, (39113/200000)⟩, ⟨26, false, (117543/250000)⟩, ⟨149, false, (494897/1000000)⟩, ⟨145, false, (494897/1000000)⟩, ⟨345, false, (116101/250000)⟩, ⟨129, false, (64118433443/125000000000)⟩, ⟨249, false, (87173/100000)⟩, ⟨124, false, (84701429837/100000000000)⟩, ⟨245, false, (332994207711/500000000000)⟩, ⟨59, false, (80588508091/125000000000)⟩, ⟨49, false, (16507309687/20000000000)⟩, ⟨35, false, (865929/1000000)⟩, ⟨34, false, (192842413527/250000000000)⟩, ⟨29, false, (4202138453/7812500000)⟩, ⟨28, false, (45206315263/100000000000)⟩, ⟨24, false, (164042968017/250000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (133899/250000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (505103/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (505103/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (133899/250000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 14, 15, 17, 19, 20, 22, 23, 25, 26, 32, 33, 34, 35, 39, 40, 42, 45, 47, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 15, [7, 9, 67, 63, 43], ⟨129, true, (131537/1000000)⟩⟩, ⟨.polynomial 17, [64, 50, 63, 4, 22], ⟨479, true, (13287/100000)⟩⟩, ⟨.polynomial 46, [27, 2, 12, 17, 63, 70, 24], ⟨47, true, (36237/125000)⟩⟩, ⟨.polynomial 18, [31, 60, 67, 74, 72, 8, 40], ⟨26, true, (43573/200000)⟩⟩, ⟨.polynomial 47, [9, 33, 61, 69, 17, 14, 27], ⟨256, true, (18323/125000)⟩⟩, ⟨.polynomial 19, [54, 70, 67, 34, 31, 60, 40], ⟨267, true, (151/800)⟩⟩, ⟨.polynomial 61, [64, 75, 33, 66, 30, 7, 50], ⟨146, true, (64851/500000)⟩⟩, ⟨.polynomial 48, [18, 57, 4, 27, 22, 61, 21], ⟨68, true, (99219/500000)⟩⟩]
def state23 : List Endpoint := [⟨68, true, (99219/500000)⟩, ⟨146, true, (64851/500000)⟩, ⟨267, true, (151/800)⟩, ⟨256, true, (18323/125000)⟩, ⟨26, true, (43573/200000)⟩, ⟨47, true, (36237/125000)⟩, ⟨479, true, (13287/100000)⟩, ⟨129, true, (131537/1000000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 62, [80, 57, 24, 70, 4, 59, 39], ⟨79, true, (24929/250000)⟩⟩, ⟨.polynomial 24, [5, 78, 73], ⟨24, true, (80773/200000)⟩⟩, ⟨.polynomial 49, [79, 2, 64], ⟨48, true, (192219/500000)⟩⟩, ⟨.polynomial 26, [8, 2, 9], ⟨49, true, (261241/500000)⟩⟩, ⟨.polynomial 50, [80, 12, 65], ⟨15, true, (10009/31250)⟩⟩, ⟨.polynomial 51, [52, 75, 11], ⟨247, false, (32293/50000)⟩⟩, ⟨.polynomial 28, [8, 76, 63], ⟨269, true, (1499/4000)⟩⟩, ⟨.polynomial 63, [75, 72, 16], ⟨345, true, (144993/500000)⟩⟩]
def state24 : List Endpoint := [⟨345, true, (144993/500000)⟩, ⟨269, true, (1499/4000)⟩, ⟨247, false, (32293/50000)⟩, ⟨15, true, (10009/31250)⟩, ⟨49, true, (261241/500000)⟩, ⟨48, true, (192219/500000)⟩, ⟨24, true, (80773/200000)⟩, ⟨79, true, (24929/250000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 52, [5, 64], ⟨248, true, (34463/250000)⟩⟩, ⟨.polynomial 53, [32, 36], ⟨36, true, (219559/1000000)⟩⟩, ⟨.polynomial 31, [5], ⟨13, true, (10009/31250)⟩⟩, ⟨.polynomial 32, [29], ⟨134, false, (671601/1000000)⟩⟩, ⟨.polynomial 33, [4], ⟨135, false, (355007/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [69, 85, 90, 17, 28, 60], ⟨269, false, (605059/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [70, 86, 91, 18, 3, 28, 2], ⟨136, false, (420163/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [71, 87, 92, 19, 11, 86], ⟨469, true, (172413/1000000)⟩⟩]
def state25 : List Endpoint := [⟨469, true, (172413/1000000)⟩, ⟨136, false, (420163/1000000)⟩, ⟨269, false, (605059/1000000)⟩, ⟨135, false, (355007/500000)⟩, ⟨134, false, (671601/1000000)⟩, ⟨13, true, (10009/31250)⟩, ⟨36, true, (219559/1000000)⟩, ⟨248, true, (34463/250000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [69, 84, 93, 6, 11, 82, 34], ⟨156, true, (69711/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [70, 85, 94, 7, 25, 58, 80], ⟨167, true, (110343/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [68, 78, 17, 94, 22, 21, 11], ⟨267, true, (189779/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [69, 79, 18, 95, 96, 28, 3], ⟨467, true, (53077/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [69, 29, 23, 92, 94, 87, 32], ⟨368, true, (25279/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,7, false⟩, [15, 1, 2, 93, 47, 46], ⟨67, false, (416029/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 1,9, false⟩, [69, 6, 15, 94, 68, 65], ⟨169, false, (90093/200000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,2, true⟩, [9, 80, 93, 4, 65, 77], ⟨27, false, (88959/200000)⟩⟩]
def state26 : List Endpoint := [⟨27, false, (88959/200000)⟩, ⟨169, false, (90093/200000)⟩, ⟨67, false, (416029/1000000)⟩, ⟨368, true, (25279/250000)⟩, ⟨467, true, (53077/500000)⟩, ⟨267, true, (189779/1000000)⟩, ⟨167, true, (110343/1000000)⟩, ⟨156, true, (69711/200000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(2,6,9), 7, 0,4, true⟩, [10, 81, 94, 5, 22, 101, 75], ⟨47, false, (61909/125000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,9, false⟩, [11, 82, 95, 6, 96, 9], ⟨479, true, (133171/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [71, 35, 91, 94, 15, 36, 21], ⟨16, true, (165143/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [71, 88, 90, 47, 46, 106, 16], ⟨37, true, (375979/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [72, 89, 91, 48, 44, 41, 42], ⟨237, true, (117973/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [73, 90, 92, 49, 74, 17], ⟨347, false, (25323/50000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,5, true⟩, [74, 91, 93, 50, 22, 17], ⟨357, false, (6073/15625)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 2,3, false⟩, [69, 89, 93, 11, 47, 2, 105], ⟨236, true, (50369/500000)⟩⟩]
def state27 : List Endpoint := [⟨236, true, (50369/500000)⟩, ⟨357, false, (6073/15625)⟩, ⟨347, false, (25323/50000)⟩, ⟨237, true, (117973/1000000)⟩, ⟨37, true, (375979/1000000)⟩, ⟨16, true, (165143/500000)⟩, ⟨479, true, (133171/1000000)⟩, ⟨47, false, (61909/125000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨236, true, (50369/500000)⟩, ⟨357, false, (6073/15625)⟩, ⟨347, false, (25323/50000)⟩, ⟨37, true, (375979/1000000)⟩, ⟨16, true, (165143/500000)⟩, ⟨479, true, (133171/1000000)⟩, ⟨47, false, (61909/125000)⟩, ⟨27, false, (88959/200000)⟩, ⟨169, false, (90093/200000)⟩, ⟨67, false, (416029/1000000)⟩, ⟨368, true, (25279/250000)⟩, ⟨267, true, (189779/1000000)⟩, ⟨167, true, (110343/1000000)⟩, ⟨156, true, (69711/200000)⟩, ⟨136, false, (420163/1000000)⟩, ⟨269, false, (605059/1000000)⟩, ⟨135, false, (355007/500000)⟩, ⟨134, false, (671601/1000000)⟩, ⟨13, true, (10009/31250)⟩, ⟨36, true, (219559/1000000)⟩, ⟨248, true, (34463/250000)⟩, ⟨345, true, (144993/500000)⟩, ⟨15, true, (10009/31250)⟩, ⟨24, true, (80773/200000)⟩, ⟨79, true, (24929/250000)⟩, ⟨146, true, (64851/500000)⟩, ⟨26, true, (43573/200000)⟩, ⟨47, true, (36237/125000)⟩, ⟨129, true, (131537/1000000)⟩, ⟨456, true, (51993/500000)⟩, ⟨358, true, (75561/500000)⟩, ⟨235, true, (4707/31250)⟩, ⟨145, true, (328399/1000000)⟩, ⟨478, false, (254241/500000)⟩, ⟨126, false, (593737/1000000)⟩, ⟨69, false, (667639/1000000)⟩, ⟨137, true, (39113/200000)⟩, ⟨26, false, (117543/250000)⟩, ⟨149, false, (494897/1000000)⟩, ⟨145, false, (494897/1000000)⟩, ⟨345, false, (116101/250000)⟩, ⟨129, false, (64118433443/125000000000)⟩, ⟨249, false, (87173/100000)⟩, ⟨124, false, (84701429837/100000000000)⟩, ⟨245, false, (332994207711/500000000000)⟩, ⟨59, false, (80588508091/125000000000)⟩, ⟨49, false, (16507309687/20000000000)⟩, ⟨35, false, (865929/1000000)⟩, ⟨34, false, (192842413527/250000000000)⟩, ⟨29, false, (4202138453/7812500000)⟩, ⟨28, false, (45206315263/100000000000)⟩, ⟨24, false, (164042968017/250000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (133899/250000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (505103/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (505103/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (133899/250000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 27, 30, 31, 33, 36, 37, 39, 41, 44, 45, 50, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [8, 52, 54, 12, 32, 29, 59], ⟨457, true, (143867/1000000)⟩⟩, ⟨.polynomial 1, [20, 73, 64], ⟨34, true, (405559/1000000)⟩⟩, ⟨.polynomial 35, [29, 26, 7], ⟨49, true, (522783/1000000)⟩⟩, ⟨.polynomial 64, [14, 68, 55], ⟨269, true, (375779/1000000)⟩⟩, ⟨.polynomial 37, [3, 62, 60], ⟨145, true, (329867/1000000)⟩⟩, ⟨.polynomial 38, [63, 10, 59], ⟨149, true, (319171/1000000)⟩⟩, ⟨.polynomial 55, [18, 60, 58], ⟨169, true, (296343/1000000)⟩⟩, ⟨.polynomial 40, [83, 27, 30, 76, 57], ⟨234, true, (111443/1000000)⟩⟩]
def state28 : List Endpoint := [⟨234, true, (111443/1000000)⟩, ⟨169, true, (296343/1000000)⟩, ⟨149, true, (319171/1000000)⟩, ⟨145, true, (329867/1000000)⟩, ⟨269, true, (375779/1000000)⟩, ⟨49, true, (522783/1000000)⟩, ⟨34, true, (405559/1000000)⟩, ⟨457, true, (143867/1000000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 6, [31, 36, 83, 74, 51], ⟨29, true, (138917/1000000)⟩⟩, ⟨.polynomial 56, [85, 70, 27, 40, 56], ⟨123, true, (22647/200000)⟩⟩, ⟨.polynomial 57, [28, 40, 83, 71, 57], ⟨138, true, (113419/1000000)⟩⟩, ⟨.polynomial 58, [1, 71, 11, 72, 25], ⟨235, true, (153477/1000000)⟩⟩, ⟨.polynomial 42, [73, 22, 72, 1, 26], ⟨358, true, (77/500)⟩⟩, ⟨.polynomial 11, [85, 79, 10, 80, 64], ⟨469, true, (21557/125000)⟩⟩, ⟨.polynomial 44, [32, 9, 36, 78, 30], ⟨14, true, (75331/200000)⟩⟩, ⟨.polynomial 65, [41, 8, 19, 11, 50], ⟨126, true, (282603/1000000)⟩⟩]
def state29 : List Endpoint := [⟨126, true, (282603/1000000)⟩, ⟨14, true, (75331/200000)⟩, ⟨469, true, (21557/125000)⟩, ⟨358, true, (77/500)⟩, ⟨235, true, (153477/1000000)⟩, ⟨138, true, (113419/1000000)⟩, ⟨123, true, (22647/200000)⟩, ⟨29, true, (138917/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 60, [79, 29, 76, 41, 30], ⟨456, true, (52929/500000)⟩⟩, ⟨.polynomial 45, [20, 73, 88, 53, 18], ⟨17, true, (34189/250000)⟩⟩, ⟨.polynomial 15, [9, 12, 88, 84, 64], ⟨129, true, (131917/1000000)⟩⟩, ⟨.polynomial 17, [85, 71, 84, 5, 34], ⟨479, true, (133177/1000000)⟩⟩, ⟨.polynomial 46, [41, 2, 15, 23, 84, 91, 36], ⟨47, true, (296691/1000000)⟩⟩, ⟨.polynomial 18, [44, 81, 88, 95, 93, 9, 61], ⟨26, true, (54717/250000)⟩⟩, ⟨.polynomial 47, [10, 47, 82, 90, 22, 17, 39], ⟨256, true, (149063/1000000)⟩⟩, ⟨.polynomial 19, [75, 91, 88, 48, 19, 81, 61], ⟨267, true, (94953/500000)⟩⟩]
def state30 : List Endpoint := [⟨267, true, (94953/500000)⟩, ⟨256, true, (149063/1000000)⟩, ⟨26, true, (54717/250000)⟩, ⟨47, true, (296691/1000000)⟩, ⟨479, true, (133177/1000000)⟩, ⟨129, true, (131917/1000000)⟩, ⟨17, true, (34189/250000)⟩, ⟨456, true, (52929/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 61, [85, 96, 46, 87, 42, 7, 71], ⟨146, true, (5243/40000)⟩⟩, ⟨.polynomial 66, [48, 79, 91, 7, 16, 83, 71], ⟨127, true, (176149/1000000)⟩⟩, ⟨.polynomial 48, [24, 79, 5, 36, 29, 83, 28], ⟨68, true, (101373/500000)⟩⟩, ⟨.polynomial 62, [102, 79, 31, 92, 5, 81, 61], ⟨79, true, (100583/1000000)⟩⟩, ⟨.polynomial 24, [6, 100, 95], ⟨24, true, (101217/250000)⟩⟩, ⟨.polynomial 49, [101, 2, 86], ⟨48, true, (194373/500000)⟩⟩, ⟨.polynomial 26, [9, 2, 10], ⟨49, true, (530451/1000000)⟩⟩, ⟨.polynomial 50, [102, 13, 87], ⟨15, true, (80689/250000)⟩⟩]
def state31 : List Endpoint := [⟨15, true, (80689/250000)⟩, ⟨49, true, (530451/1000000)⟩, ⟨48, true, (194373/500000)⟩, ⟨24, true, (101217/250000)⟩, ⟨79, true, (100583/1000000)⟩, ⟨68, true, (101373/500000)⟩, ⟨127, true, (176149/1000000)⟩, ⟨146, true, (5243/40000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨15, true, (80689/250000)⟩, ⟨49, true, (530451/1000000)⟩, ⟨48, true, (194373/500000)⟩, ⟨24, true, (101217/250000)⟩, ⟨79, true, (100583/1000000)⟩, ⟨127, true, (176149/1000000)⟩, ⟨146, true, (5243/40000)⟩, ⟨267, true, (94953/500000)⟩, ⟨256, true, (149063/1000000)⟩, ⟨26, true, (54717/250000)⟩, ⟨47, true, (296691/1000000)⟩, ⟨479, true, (133177/1000000)⟩, ⟨129, true, (131917/1000000)⟩, ⟨17, true, (34189/250000)⟩, ⟨456, true, (52929/500000)⟩, ⟨126, true, (282603/1000000)⟩, ⟨14, true, (75331/200000)⟩, ⟨358, true, (77/500)⟩, ⟨235, true, (153477/1000000)⟩, ⟨123, true, (22647/200000)⟩, ⟨29, true, (138917/1000000)⟩, ⟨234, true, (111443/1000000)⟩, ⟨145, true, (329867/1000000)⟩, ⟨34, true, (405559/1000000)⟩, ⟨457, true, (143867/1000000)⟩, ⟨37, true, (375979/1000000)⟩, ⟨47, false, (61909/125000)⟩, ⟨27, false, (88959/200000)⟩, ⟨67, false, (416029/1000000)⟩, ⟨478, false, (254241/500000)⟩, ⟨126, false, (593737/1000000)⟩, ⟨69, false, (667639/1000000)⟩, ⟨137, true, (39113/200000)⟩, ⟨26, false, (117543/250000)⟩, ⟨149, false, (494897/1000000)⟩, ⟨145, false, (494897/1000000)⟩, ⟨345, false, (116101/250000)⟩, ⟨129, false, (64118433443/125000000000)⟩, ⟨249, false, (87173/100000)⟩, ⟨124, false, (84701429837/100000000000)⟩, ⟨245, false, (332994207711/500000000000)⟩, ⟨59, false, (80588508091/125000000000)⟩, ⟨49, false, (16507309687/20000000000)⟩, ⟨35, false, (865929/1000000)⟩, ⟨34, false, (192842413527/250000000000)⟩, ⟨29, false, (4202138453/7812500000)⟩, ⟨28, false, (45206315263/100000000000)⟩, ⟨24, false, (164042968017/250000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (133899/250000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (505103/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (133899/250000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 22, 23, 24, 27, 30, 31, 35, 38, 39, 41, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 67, [63, 15, 6], ⟨124, true, (253339/500000)⟩⟩, ⟨.polynomial 51, [39, 62, 12], ⟨247, false, (645553/1000000)⟩⟩, ⟨.polynomial 28, [9, 63, 50], ⟨269, true, (187953/500000)⟩⟩, ⟨.polynomial 63, [62, 59, 17], ⟨345, true, (145929/500000)⟩⟩, ⟨.polynomial 52, [6, 51], ⟨248, true, (34849/250000)⟩⟩, ⟨.polynomial 53, [30, 33], ⟨36, true, (223077/1000000)⟩⟩, ⟨.polynomial 31, [6], ⟨13, true, (80689/250000)⟩⟩, ⟨.polynomial 32, [29], ⟨134, false, (670133/1000000)⟩⟩]
def state32 : List Endpoint := [⟨134, false, (670133/1000000)⟩, ⟨13, true, (80689/250000)⟩, ⟨36, true, (223077/1000000)⟩, ⟨248, true, (34849/250000)⟩, ⟨345, true, (145929/500000)⟩, ⟨269, true, (187953/500000)⟩, ⟨247, false, (645553/1000000)⟩, ⟨124, true, (253339/500000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 33, [4], ⟨135, false, (354071/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [56, 72, 76, 18, 29, 47], ⟨269, false, (604939/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [57, 73, 77, 19, 3, 29, 2], ⟨136, false, (418383/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [58, 74, 78, 20, 12, 73], ⟨469, true, (86771/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [59, 75, 79, 21, 25, 17, 66], ⟨167, true, (55493/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [57, 72, 80, 7, 13, 70, 35], ⟨156, true, (350473/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [55, 65, 18, 80, 23, 22, 11], ⟨267, true, (95927/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [56, 66, 19, 81, 82, 29, 3], ⟨467, true, (1666/15625)⟩⟩]
def state33 : List Endpoint := [⟨467, true, (1666/15625)⟩, ⟨267, true, (95927/500000)⟩, ⟨156, true, (350473/1000000)⟩, ⟨167, true, (55493/500000)⟩, ⟨469, true, (86771/500000)⟩, ⟨136, false, (418383/1000000)⟩, ⟨269, false, (604939/1000000)⟩, ⟨135, false, (354071/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [56, 30, 24, 79, 80, 74, 33], ⟨368, true, (50759/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,7, false⟩, [15, 1, 2, 80, 44, 43], ⟨67, false, (83117/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 1,9, false⟩, [56, 6, 15, 81, 55, 52], ⟨169, false, (450441/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,2, true⟩, [9, 67, 80, 4, 52, 64], ⟨27, false, (55597/125000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,4, true⟩, [10, 68, 81, 5, 23, 87, 62], ⟨47, false, (123763/250000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,9, false⟩, [11, 69, 82, 6, 83, 9], ⟨479, true, (133371/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [58, 36, 78, 81, 15, 38, 22], ⟨16, true, (333549/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [58, 75, 77, 47, 46, 92, 16], ⟨37, true, (47289/125000)⟩⟩]
def state34 : List Endpoint := [⟨37, true, (47289/125000)⟩, ⟨16, true, (333549/1000000)⟩, ⟨479, true, (133371/1000000)⟩, ⟨47, false, (123763/250000)⟩, ⟨27, false, (55597/125000)⟩, ⟨169, false, (450441/1000000)⟩, ⟨67, false, (83117/200000)⟩, ⟨368, true, (50759/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [59, 76, 78, 48, 45, 42, 43], ⟨237, true, (59931/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [60, 77, 79, 49, 61, 17], ⟨347, false, (505543/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,5, true⟩, [61, 78, 80, 50, 22, 17], ⟨357, false, (24197/62500)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 2,3, false⟩, [56, 76, 80, 11, 48, 2, 91], ⟨236, true, (50643/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [9, 76, 78, 15, 50, 42, 83], ⟨457, true, (144559/1000000)⟩⟩, ⟨.polynomial 1, [23, 96, 88], ⟨34, true, (409077/1000000)⟩⟩, ⟨.polynomial 35, [40, 34, 8], ⟨49, true, (106129/200000)⟩⟩, ⟨.polynomial 64, [16, 92, 79], ⟨269, true, (188927/500000)⟩⟩]
def state35 : List Endpoint := [⟨269, true, (188927/500000)⟩, ⟨49, true, (106129/200000)⟩, ⟨34, true, (409077/1000000)⟩, ⟨457, true, (144559/1000000)⟩, ⟨236, true, (50643/500000)⟩, ⟨357, false, (24197/62500)⟩, ⟨347, false, (505543/1000000)⟩, ⟨237, true, (59931/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 37, [3, 86, 84], ⟨145, true, (330559/1000000)⟩⟩, ⟨.polynomial 38, [87, 11, 83], ⟨149, true, (319371/1000000)⟩⟩, ⟨.polynomial 55, [21, 84, 82], ⟨169, true, (148493/500000)⟩⟩, ⟨.polynomial 40, [106, 30, 38, 99, 81], ⟨234, true, (111967/1000000)⟩⟩, ⟨.polynomial 6, [39, 48, 106, 98, 75], ⟨29, true, (69627/500000)⟩⟩, ⟨.polynomial 56, [108, 94, 30, 55, 80], ⟨123, true, (114727/1000000)⟩⟩, ⟨.polynomial 57, [31, 55, 106, 95, 81], ⟨138, true, (57461/500000)⟩⟩, ⟨.polynomial 58, [1, 95, 11, 96, 28], ⟨235, true, (38791/250000)⟩⟩]
def state36 : List Endpoint := [⟨235, true, (38791/250000)⟩, ⟨138, true, (57461/500000)⟩, ⟨123, true, (114727/1000000)⟩, ⟨29, true, (69627/500000)⟩, ⟨234, true, (111967/1000000)⟩, ⟨169, true, (148493/500000)⟩, ⟨149, true, (319371/1000000)⟩, ⟨145, true, (330559/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨235, true, (38791/250000)⟩, ⟨138, true, (57461/500000)⟩, ⟨123, true, (114727/1000000)⟩, ⟨29, true, (69627/500000)⟩, ⟨234, true, (111967/1000000)⟩, ⟨169, true, (148493/500000)⟩, ⟨149, true, (319371/1000000)⟩, ⟨145, true, (330559/1000000)⟩, ⟨269, true, (188927/500000)⟩, ⟨49, true, (106129/200000)⟩, ⟨34, true, (409077/1000000)⟩, ⟨457, true, (144559/1000000)⟩, ⟨236, true, (50643/500000)⟩, ⟨357, false, (24197/62500)⟩, ⟨347, false, (505543/1000000)⟩, ⟨37, true, (47289/125000)⟩, ⟨16, true, (333549/1000000)⟩, ⟨47, false, (123763/250000)⟩, ⟨27, false, (55597/125000)⟩, ⟨67, false, (83117/200000)⟩, ⟨368, true, (50759/500000)⟩, ⟨156, true, (350473/1000000)⟩, ⟨136, false, (418383/1000000)⟩, ⟨269, false, (604939/1000000)⟩, ⟨135, false, (354071/500000)⟩, ⟨134, false, (670133/1000000)⟩, ⟨13, true, (80689/250000)⟩, ⟨345, true, (145929/500000)⟩, ⟨124, true, (253339/500000)⟩, ⟨15, true, (80689/250000)⟩, ⟨24, true, (101217/250000)⟩, ⟨146, true, (5243/40000)⟩, ⟨26, true, (54717/250000)⟩, ⟨47, true, (296691/1000000)⟩, ⟨478, false, (254241/500000)⟩, ⟨126, false, (593737/1000000)⟩, ⟨69, false, (667639/1000000)⟩, ⟨137, true, (39113/200000)⟩, ⟨26, false, (117543/250000)⟩, ⟨149, false, (494897/1000000)⟩, ⟨145, false, (494897/1000000)⟩, ⟨345, false, (116101/250000)⟩, ⟨129, false, (64118433443/125000000000)⟩, ⟨249, false, (87173/100000)⟩, ⟨124, false, (84701429837/100000000000)⟩, ⟨245, false, (332994207711/500000000000)⟩, ⟨59, false, (80588508091/125000000000)⟩, ⟨49, false, (16507309687/20000000000)⟩, ⟨35, false, (865929/1000000)⟩, ⟨34, false, (192842413527/250000000000)⟩, ⟨29, false, (4202138453/7812500000)⟩, ⟨28, false, (45206315263/100000000000)⟩, ⟨24, false, (164042968017/250000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (133899/250000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (505103/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (133899/250000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 19, 20, 22, 23, 26, 29, 30, 31, 32, 33, 36, 39, 40, 43, 46, 49, 50, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.polynomial 42, [62, 20, 61, 1, 22], ⟨358, true, (9719/62500)⟩⟩, ⟨.polynomial 11, [73, 68, 10, 69, 53], ⟨469, true, (17357/100000)⟩⟩, ⟨.polynomial 44, [28, 9, 31, 67, 26], ⟨14, true, (95219/250000)⟩⟩, ⟨.polynomial 65, [35, 8, 19, 11, 39], ⟨126, true, (286133/1000000)⟩⟩, ⟨.polynomial 60, [68, 25, 65, 35, 26], ⟨456, true, (669/6250)⟩⟩, ⟨.polynomial 45, [20, 62, 76, 42, 18], ⟨17, true, (68927/500000)⟩⟩, ⟨.polynomial 15, [9, 12, 76, 73, 53], ⟨129, true, (132081/1000000)⟩⟩, ⟨.polynomial 17, [74, 60, 73, 5, 30], ⟨479, true, (1067/8000)⟩⟩]
def state37 : List Endpoint := [⟨479, true, (1067/8000)⟩, ⟨129, true, (132081/1000000)⟩, ⟨17, true, (68927/500000)⟩, ⟨456, true, (669/6250)⟩, ⟨126, true, (286133/1000000)⟩, ⟨14, true, (95219/250000)⟩, ⟨469, true, (17357/100000)⟩, ⟨358, true, (9719/62500)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 68, [61, 38, 74, 80, 16, 41, 55], ⟨267, true, (47981/250000)⟩⟩, ⟨.polynomial 46, [36, 3, 16, 24, 74, 80, 33], ⟨47, true, (149873/500000)⟩⟩, ⟨.polynomial 18, [40, 71, 78, 84, 82, 10, 51], ⟨26, true, (109703/500000)⟩⟩, ⟨.polynomial 47, [11, 42, 72, 39, 23, 18, 36], ⟨256, true, (150627/1000000)⟩⟩, ⟨.polynomial 61, [74, 84, 41, 76, 38, 7, 60], ⟨146, true, (132083/1000000)⟩⟩, ⟨.polynomial 66, [43, 68, 80, 7, 16, 72, 60], ⟨127, true, (177223/1000000)⟩⟩, ⟨.polynomial 48, [24, 68, 4, 34, 29, 72, 28], ⟨68, true, (2563/12500)⟩⟩, ⟨.polynomial 62, [90, 68, 31, 81, 4, 70, 50], ⟨79, true, (101179/1000000)⟩⟩]
def state38 : List Endpoint := [⟨79, true, (101179/1000000)⟩, ⟨68, true, (2563/12500)⟩, ⟨127, true, (177223/1000000)⟩, ⟨146, true, (132083/1000000)⟩, ⟨256, true, (150627/1000000)⟩, ⟨26, true, (109703/500000)⟩, ⟨47, true, (149873/500000)⟩, ⟨267, true, (47981/250000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 24, [5, 88, 84], ⟨24, true, (202703/500000)⟩⟩, ⟨.polynomial 49, [89, 2, 75], ⟨48, true, (1222/3125)⟩⟩, ⟨.polynomial 26, [8, 2, 10], ⟨49, true, (5343/10000)⟩⟩, ⟨.polynomial 50, [90, 13, 76], ⟨15, true, (161927/500000)⟩⟩, ⟨.polynomial 67, [88, 16, 7], ⟨124, true, (31951/62500)⟩⟩, ⟨.polynomial 51, [64, 87, 13], ⟨247, false, (129071/200000)⟩⟩, ⟨.polynomial 28, [13, 88, 75], ⟨269, true, (94481/250000)⟩⟩, ⟨.polynomial 63, [87, 84, 18], ⟨345, true, (3663/12500)⟩⟩]
def state39 : List Endpoint := [⟨345, true, (3663/12500)⟩, ⟨269, true, (94481/250000)⟩, ⟨247, false, (129071/200000)⟩, ⟨124, true, (31951/62500)⟩, ⟨15, true, (161927/500000)⟩, ⟨49, true, (5343/10000)⟩, ⟨48, true, (1222/3125)⟩, ⟨24, true, (202703/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 52, [6, 76], ⟨248, true, (140219/1000000)⟩⟩, ⟨.polynomial 53, [40, 44], ⟨36, true, (1797/8000)⟩⟩, ⟨.polynomial 31, [6], ⟨13, true, (161927/500000)⟩⟩, ⟨.polynomial 32, [34], ⟨134, false, (669441/1000000)⟩⟩, ⟨.polynomial 33, [4], ⟨135, false, (8837/12500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [81, 97, 101, 18, 2, 31, 1], ⟨136, false, (5219/12500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [82, 98, 102, 19, 11, 97], ⟨469, true, (21761/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [83, 99, 103, 20, 25, 17, 90], ⟨167, true, (55647/500000)⟩⟩]
def state40 : List Endpoint := [⟨167, true, (55647/500000)⟩, ⟨469, true, (21761/125000)⟩, ⟨136, false, (5219/12500)⟩, ⟨135, false, (8837/12500)⟩, ⟨134, false, (669441/1000000)⟩, ⟨13, true, (161927/500000)⟩, ⟨36, true, (1797/8000)⟩, ⟨248, true, (140219/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨167, true, (55647/500000)⟩, ⟨469, true, (21761/125000)⟩, ⟨136, false, (5219/12500)⟩, ⟨135, false, (8837/12500)⟩, ⟨134, false, (669441/1000000)⟩, ⟨13, true, (161927/500000)⟩, ⟨36, true, (1797/8000)⟩, ⟨248, true, (140219/1000000)⟩, ⟨345, true, (3663/12500)⟩, ⟨269, true, (94481/250000)⟩, ⟨247, false, (129071/200000)⟩, ⟨124, true, (31951/62500)⟩, ⟨15, true, (161927/500000)⟩, ⟨24, true, (202703/500000)⟩, ⟨79, true, (101179/1000000)⟩, ⟨146, true, (132083/1000000)⟩, ⟨256, true, (150627/1000000)⟩, ⟨26, true, (109703/500000)⟩, ⟨47, true, (149873/500000)⟩, ⟨129, true, (132081/1000000)⟩, ⟨456, true, (669/6250)⟩, ⟨14, true, (95219/250000)⟩, ⟨358, true, (9719/62500)⟩, ⟨235, true, (38791/250000)⟩, ⟨123, true, (114727/1000000)⟩, ⟨234, true, (111967/1000000)⟩, ⟨145, true, (330559/1000000)⟩, ⟨34, true, (409077/1000000)⟩, ⟨457, true, (144559/1000000)⟩, ⟨47, false, (123763/250000)⟩, ⟨27, false, (55597/125000)⟩, ⟨478, false, (254241/500000)⟩, ⟨126, false, (593737/1000000)⟩, ⟨69, false, (667639/1000000)⟩, ⟨137, true, (39113/200000)⟩, ⟨26, false, (117543/250000)⟩, ⟨149, false, (494897/1000000)⟩, ⟨145, false, (494897/1000000)⟩, ⟨345, false, (116101/250000)⟩, ⟨129, false, (64118433443/125000000000)⟩, ⟨249, false, (87173/100000)⟩, ⟨124, false, (84701429837/100000000000)⟩, ⟨245, false, (332994207711/500000000000)⟩, ⟨59, false, (80588508091/125000000000)⟩, ⟨49, false, (16507309687/20000000000)⟩, ⟨35, false, (865929/1000000)⟩, ⟨34, false, (192842413527/250000000000)⟩, ⟨29, false, (4202138453/7812500000)⟩, ⟨28, false, (45206315263/100000000000)⟩, ⟨24, false, (164042968017/250000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (133899/250000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (505103/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (133899/250000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 19, 20, 21, 22, 25, 27, 29, 31, 32, 34, 36, 39, 42, 43, 49, 50, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [46, 61, 69, 6, 12, 59, 26], ⟨156, true, (70267/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [44, 54, 15, 69, 18, 17, 10], ⟨267, true, (24167/125000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [45, 55, 16, 70, 71, 22, 3], ⟨467, true, (1069/10000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [45, 23, 19, 68, 69, 63, 25], ⟨368, true, (3179/31250)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,7, false⟩, [14, 1, 2, 69, 34, 33], ⟨67, false, (51923/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,9, false⟩, [45, 6, 14, 70, 45], ⟨269, false, (302321/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 1,9, false⟩, [46, 7, 15, 71, 45, 42], ⟨169, false, (450399/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,2, true⟩, [1, 57, 70, 5, 42, 54], ⟨27, false, (444731/1000000)⟩⟩]
def state41 : List Endpoint := [⟨27, false, (444731/1000000)⟩, ⟨169, false, (450399/1000000)⟩, ⟨269, false, (302321/500000)⟩, ⟨67, false, (51923/125000)⟩, ⟨368, true, (3179/31250)⟩, ⟨467, true, (1069/10000)⟩, ⟨267, true, (24167/125000)⟩, ⟨156, true, (70267/200000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(2,6,9), 7, 0,4, true⟩, [2, 58, 71, 6, 21, 77, 52], ⟨47, false, (494807/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,9, false⟩, [3, 59, 72, 7, 73, 10], ⟨479, true, (1669/12500)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [48, 30, 68, 71, 15, 31, 22], ⟨16, true, (335273/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [48, 65, 67, 39, 38, 82, 16], ⟨37, true, (379659/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [49, 66, 68, 40, 37, 35, 36], ⟨237, true, (12089/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [50, 67, 69, 41, 51, 17], ⟨347, false, (505111/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,5, true⟩, [51, 68, 70, 42, 22, 17], ⟨357, false, (24137/62500)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 2,3, false⟩, [46, 66, 70, 12, 40, 2, 81], ⟨236, true, (10157/100000)⟩⟩]
def state42 : List Endpoint := [⟨236, true, (10157/100000)⟩, ⟨357, false, (24137/62500)⟩, ⟨347, false, (505111/1000000)⟩, ⟨237, true, (12089/100000)⟩, ⟨37, true, (379659/1000000)⟩, ⟨16, true, (335273/1000000)⟩, ⟨479, true, (1669/12500)⟩, ⟨47, false, (494807/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [9, 66, 68, 16, 42, 36, 73], ⟨457, true, (144951/1000000)⟩⟩, ⟨.polynomial 1, [23, 86, 78], ⟨34, true, (657/1600)⟩⟩, ⟨.polynomial 35, [36, 32, 8], ⟨49, true, (106889/200000)⟩⟩, ⟨.polynomial 64, [17, 82, 69], ⟨269, true, (47417/125000)⟩⟩, ⟨.polynomial 37, [3, 76, 74], ⟨145, true, (330951/1000000)⟩⟩, ⟨.polynomial 38, [77, 11, 73], ⟨149, true, (1997/6250)⟩⟩, ⟨.polynomial 55, [22, 74, 72], ⟨169, true, (148647/500000)⟩⟩, ⟨.polynomial 40, [96, 30, 36, 89, 71], ⟨234, true, (112247/1000000)⟩⟩]
def state43 : List Endpoint := [⟨234, true, (112247/1000000)⟩, ⟨169, true, (148647/500000)⟩, ⟨149, true, (1997/6250)⟩, ⟨145, true, (330951/1000000)⟩, ⟨269, true, (47417/125000)⟩, ⟨49, true, (106889/200000)⟩, ⟨34, true, (657/1600)⟩, ⟨457, true, (144951/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 6, [37, 43, 96, 88, 65], ⟨29, true, (139417/1000000)⟩⟩, ⟨.polynomial 56, [98, 84, 30, 48, 70], ⟨123, true, (115553/1000000)⟩⟩, ⟨.polynomial 57, [31, 48, 96, 85, 71], ⟨138, true, (723/6250)⟩⟩, ⟨.polynomial 58, [1, 85, 11, 86, 29], ⟨235, true, (156033/1000000)⟩⟩, ⟨.polynomial 42, [87, 24, 86, 1, 30], ⟨358, true, (19533/125000)⟩⟩, ⟨.polynomial 11, [98, 93, 10, 94, 78], ⟨469, true, (43527/250000)⟩⟩, ⟨.polynomial 44, [35, 9, 42, 92, 33], ⟨14, true, (382991/1000000)⟩⟩, ⟨.polynomial 65, [48, 8, 20, 11, 64], ⟨126, true, (288193/1000000)⟩⟩]
def state44 : List Endpoint := [⟨126, true, (288193/1000000)⟩, ⟨14, true, (382991/1000000)⟩, ⟨469, true, (43527/250000)⟩, ⟨358, true, (19533/125000)⟩, ⟨235, true, (156033/1000000)⟩, ⟨138, true, (723/6250)⟩, ⟨123, true, (115553/1000000)⟩, ⟨29, true, (139417/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 60, [93, 31, 90, 47, 34], ⟨456, true, (53839/500000)⟩⟩, ⟨.polynomial 45, [21, 87, 101, 67, 18], ⟨17, true, (138521/1000000)⟩⟩, ⟨.polynomial 15, [9, 12, 101, 98, 78], ⟨129, true, (132169/1000000)⟩⟩, ⟨.polynomial 17, [99, 85, 98, 5, 29], ⟨479, true, (133523/1000000)⟩⟩, ⟨.polynomial 68, [86, 49, 99, 105, 16, 54, 80], ⟨267, true, (193921/1000000)⟩⟩, ⟨.polynomial 46, [45, 3, 16, 25, 99, 105, 40], ⟨47, true, (150797/500000)⟩⟩, ⟨.polynomial 18, [51, 96, 103, 109, 107, 10, 76], ⟨26, true, (27461/125000)⟩⟩, ⟨.polynomial 47, [11, 54, 97, 50, 23, 18, 43], ⟨256, true, (76009/500000)⟩⟩]
def state45 : List Endpoint := [⟨256, true, (76009/500000)⟩, ⟨26, true, (27461/125000)⟩, ⟨47, true, (150797/500000)⟩, ⟨267, true, (193921/1000000)⟩, ⟨479, true, (133523/1000000)⟩, ⟨129, true, (132169/1000000)⟩, ⟨17, true, (138521/1000000)⟩, ⟨456, true, (53839/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨256, true, (76009/500000)⟩, ⟨26, true, (27461/125000)⟩, ⟨47, true, (150797/500000)⟩, ⟨267, true, (193921/1000000)⟩, ⟨479, true, (133523/1000000)⟩, ⟨129, true, (132169/1000000)⟩, ⟨17, true, (138521/1000000)⟩, ⟨456, true, (53839/500000)⟩, ⟨126, true, (288193/1000000)⟩, ⟨14, true, (382991/1000000)⟩, ⟨358, true, (19533/125000)⟩, ⟨235, true, (156033/1000000)⟩, ⟨123, true, (115553/1000000)⟩, ⟨29, true, (139417/1000000)⟩, ⟨234, true, (112247/1000000)⟩, ⟨145, true, (330951/1000000)⟩, ⟨34, true, (657/1600)⟩, ⟨457, true, (144951/1000000)⟩, ⟨347, false, (505111/1000000)⟩, ⟨37, true, (379659/1000000)⟩, ⟨16, true, (335273/1000000)⟩, ⟨47, false, (494807/1000000)⟩, ⟨27, false, (444731/1000000)⟩, ⟨67, false, (51923/125000)⟩, ⟨368, true, (3179/31250)⟩, ⟨13, true, (161927/500000)⟩, ⟨15, true, (161927/500000)⟩, ⟨24, true, (202703/500000)⟩, ⟨478, false, (254241/500000)⟩, ⟨126, false, (593737/1000000)⟩, ⟨69, false, (667639/1000000)⟩, ⟨137, true, (39113/200000)⟩, ⟨26, false, (117543/250000)⟩, ⟨149, false, (494897/1000000)⟩, ⟨145, false, (494897/1000000)⟩, ⟨345, false, (116101/250000)⟩, ⟨129, false, (64118433443/125000000000)⟩, ⟨249, false, (87173/100000)⟩, ⟨124, false, (84701429837/100000000000)⟩, ⟨245, false, (332994207711/500000000000)⟩, ⟨59, false, (80588508091/125000000000)⟩, ⟨49, false, (16507309687/20000000000)⟩, ⟨35, false, (865929/1000000)⟩, ⟨34, false, (192842413527/250000000000)⟩, ⟨29, false, (4202138453/7812500000)⟩, ⟨28, false, (45206315263/100000000000)⟩, ⟨24, false, (164042968017/250000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (133899/250000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (505103/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (133899/250000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 15, 16, 19, 22, 23, 26, 28, 29, 31, 32, 35, 36, 45, 52, 53, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.polynomial 61, [56, 66, 26, 58, 25, 7, 42], ⟨146, true, (5303/40000)⟩⟩, ⟨.polynomial 66, [28, 50, 62, 7, 14, 54, 42], ⟨127, true, (177863/1000000)⟩⟩, ⟨.polynomial 48, [18, 50, 4, 26, 21, 54, 20], ⟨68, true, (41249/200000)⟩⟩, ⟨.polynomial 62, [72, 50, 23, 63, 4, 52, 32], ⟨79, true, (101493/1000000)⟩⟩, ⟨.polynomial 24, [5, 70, 66], ⟨24, true, (50711/125000)⟩⟩, ⟨.polynomial 49, [71, 2, 57], ⟨48, true, (78449/200000)⟩⟩, ⟨.polynomial 26, [8, 2, 10], ⟨49, true, (53661/100000)⟩⟩, ⟨.polynomial 50, [72, 13, 58], ⟨15, true, (324521/1000000)⟩⟩]
def state46 : List Endpoint := [⟨15, true, (324521/1000000)⟩, ⟨49, true, (53661/100000)⟩, ⟨48, true, (78449/200000)⟩, ⟨24, true, (50711/125000)⟩, ⟨79, true, (101493/1000000)⟩, ⟨68, true, (41249/200000)⟩, ⟨127, true, (177863/1000000)⟩, ⟨146, true, (5303/40000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 67, [70, 16, 7], ⟨124, true, (64221/125000)⟩⟩, ⟨.polynomial 51, [46, 69, 13], ⟨247, false, (645207/1000000)⟩⟩, ⟨.polynomial 28, [13, 70, 57], ⟨269, true, (379921/1000000)⟩⟩, ⟨.polynomial 63, [69, 66, 18], ⟨345, true, (146839/500000)⟩⟩, ⟨.polynomial 52, [6, 58], ⟨248, true, (140651/1000000)⟩⟩, ⟨.polynomial 53, [32, 36], ⟨36, true, (451/2000)⟩⟩, ⟨.polynomial 31, [6], ⟨13, true, (324521/1000000)⟩⟩, ⟨.polynomial 32, [30], ⟨134, false, (669049/1000000)⟩⟩]
def state47 : List Endpoint := [⟨134, false, (669049/1000000)⟩, ⟨13, true, (324521/1000000)⟩, ⟨36, true, (451/2000)⟩, ⟨248, true, (140651/1000000)⟩, ⟨345, true, (146839/500000)⟩, ⟨269, true, (379921/1000000)⟩, ⟨247, false, (645207/1000000)⟩, ⟨124, true, (64221/125000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 33, [4], ⟨135, false, (353161/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [63, 79, 83, 18, 2, 29, 1], ⟨136, false, (417027/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [64, 80, 84, 19, 11, 79], ⟨469, true, (34883/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [65, 81, 85, 20, 25, 17, 72], ⟨167, true, (111479/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [63, 78, 86, 6, 12, 76, 35], ⟨156, true, (43981/125000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [61, 71, 17, 86, 22, 21, 10], ⟨267, true, (97327/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [62, 72, 18, 87, 88, 29, 3], ⟨467, true, (53527/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [62, 30, 23, 85, 86, 80, 33], ⟨368, true, (50917/500000)⟩⟩]
def state48 : List Endpoint := [⟨368, true, (50917/500000)⟩, ⟨467, true, (53527/500000)⟩, ⟨267, true, (97327/500000)⟩, ⟨156, true, (43981/125000)⟩, ⟨167, true, (111479/1000000)⟩, ⟨469, true, (34883/200000)⟩, ⟨136, false, (417027/1000000)⟩, ⟨135, false, (353161/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 0,7, false⟩, [14, 1, 2, 86, 46, 45], ⟨67, false, (415177/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,9, false⟩, [62, 6, 14, 87, 62], ⟨269, false, (120863/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 1,9, false⟩, [63, 7, 15, 88, 62, 59], ⟨169, false, (225179/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,2, true⟩, [1, 74, 87, 5, 59, 71], ⟨27, false, (11117/25000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,4, true⟩, [2, 75, 88, 6, 23, 94, 69], ⟨47, false, (98917/200000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,9, false⟩, [3, 76, 89, 7, 90, 10], ⟨479, true, (133643/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [65, 37, 85, 88, 15, 39, 22], ⟨16, true, (33623/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [65, 82, 84, 48, 47, 99, 16], ⟨37, true, (190183/500000)⟩⟩]
def state49 : List Endpoint := [⟨37, true, (190183/500000)⟩, ⟨16, true, (33623/100000)⟩, ⟨479, true, (133643/1000000)⟩, ⟨47, false, (98917/200000)⟩, ⟨27, false, (11117/25000)⟩, ⟨169, false, (225179/500000)⟩, ⟨269, false, (120863/200000)⟩, ⟨67, false, (415177/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [66, 83, 85, 49, 46, 43, 44], ⟨237, true, (121443/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [67, 84, 86, 50, 68, 17], ⟨347, false, (504867/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,5, true⟩, [68, 85, 87, 51, 22, 17], ⟨357, false, (192837/500000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 2,3, false⟩, [63, 83, 87, 12, 49, 2, 98], ⟨236, true, (50861/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [9, 83, 85, 16, 51, 43, 90], ⟨457, true, (9073/62500)⟩⟩, ⟨.polynomial 1, [23, 103, 95], ⟨34, true, (823/2000)⟩⟩, ⟨.polynomial 35, [40, 34, 8], ⟨49, true, (53673/100000)⟩⟩, ⟨.polynomial 64, [17, 99, 86], ⟨269, true, (190327/500000)⟩⟩]
def state50 : List Endpoint := [⟨269, true, (190327/500000)⟩, ⟨49, true, (53673/100000)⟩, ⟨34, true, (823/2000)⟩, ⟨457, true, (9073/62500)⟩, ⟨236, true, (50861/500000)⟩, ⟨357, false, (192837/500000)⟩, ⟨347, false, (504867/1000000)⟩, ⟨237, true, (121443/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨269, true, (190327/500000)⟩, ⟨49, true, (53673/100000)⟩, ⟨34, true, (823/2000)⟩, ⟨457, true, (9073/62500)⟩, ⟨236, true, (50861/500000)⟩, ⟨357, false, (192837/500000)⟩, ⟨347, false, (504867/1000000)⟩, ⟨37, true, (190183/500000)⟩, ⟨16, true, (33623/100000)⟩, ⟨479, true, (133643/1000000)⟩, ⟨47, false, (98917/200000)⟩, ⟨27, false, (11117/25000)⟩, ⟨269, false, (120863/200000)⟩, ⟨67, false, (415177/1000000)⟩, ⟨368, true, (50917/500000)⟩, ⟨156, true, (43981/125000)⟩, ⟨167, true, (111479/1000000)⟩, ⟨136, false, (417027/1000000)⟩, ⟨135, false, (353161/500000)⟩, ⟨134, false, (669049/1000000)⟩, ⟨13, true, (324521/1000000)⟩, ⟨248, true, (140651/1000000)⟩, ⟨345, true, (146839/500000)⟩, ⟨124, true, (64221/125000)⟩, ⟨15, true, (324521/1000000)⟩, ⟨24, true, (50711/125000)⟩, ⟨146, true, (5303/40000)⟩, ⟨26, true, (27461/125000)⟩, ⟨47, true, (150797/500000)⟩, ⟨129, true, (132169/1000000)⟩, ⟨358, true, (19533/125000)⟩, ⟨235, true, (156033/1000000)⟩, ⟨478, false, (254241/500000)⟩, ⟨126, false, (593737/1000000)⟩, ⟨69, false, (667639/1000000)⟩, ⟨137, true, (39113/200000)⟩, ⟨26, false, (117543/250000)⟩, ⟨149, false, (494897/1000000)⟩, ⟨145, false, (494897/1000000)⟩, ⟨345, false, (116101/250000)⟩, ⟨129, false, (64118433443/125000000000)⟩, ⟨249, false, (87173/100000)⟩, ⟨124, false, (84701429837/100000000000)⟩, ⟨245, false, (332994207711/500000000000)⟩, ⟨59, false, (80588508091/125000000000)⟩, ⟨49, false, (16507309687/20000000000)⟩, ⟨35, false, (865929/1000000)⟩, ⟨34, false, (192842413527/250000000000)⟩, ⟨29, false, (4202138453/7812500000)⟩, ⟨28, false, (45206315263/100000000000)⟩, ⟨24, false, (164042968017/250000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (133899/250000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (505103/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (133899/250000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 14, 15, 16, 19, 20, 22, 23, 24, 25, 27, 28, 31, 32, 35, 39, 41, 42, 45, 50, 51, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.polynomial 37, [3, 57, 55], ⟨145, true, (10349/31250)⟩⟩, ⟨.polynomial 38, [58, 10, 54], ⟨149, true, (319643/1000000)⟩⟩, ⟨.polynomial 55, [18, 55, 53], ⟨169, true, (297479/1000000)⟩⟩, ⟨.polynomial 40, [77, 24, 28, 70, 52], ⟨234, true, (56197/500000)⟩⟩, ⟨.polynomial 6, [29, 33, 77, 69, 46], ⟨29, true, (139503/1000000)⟩⟩, ⟨.polynomial 56, [79, 65, 25, 36, 51], ⟨123, true, (57999/500000)⟩⟩, ⟨.polynomial 57, [26, 36, 77, 66, 52], ⟨138, true, (23217/200000)⟩⟩, ⟨.polynomial 58, [1, 66, 11, 67, 24], ⟨235, true, (156511/1000000)⟩⟩]
def state51 : List Endpoint := [⟨235, true, (156511/1000000)⟩, ⟨138, true, (23217/200000)⟩, ⟨123, true, (57999/500000)⟩, ⟨29, true, (139503/1000000)⟩, ⟨234, true, (56197/500000)⟩, ⟨169, true, (297479/1000000)⟩, ⟨149, true, (319643/1000000)⟩, ⟨145, true, (10349/31250)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 42, [68, 22, 67, 1, 25], ⟨358, true, (6267/40000)⟩⟩, ⟨.polynomial 11, [79, 74, 10, 75, 59], ⟨469, true, (5451/31250)⟩⟩, ⟨.polynomial 44, [30, 9, 34, 73, 28], ⟨14, true, (192113/500000)⟩⟩, ⟨.polynomial 65, [38, 8, 19, 11, 45], ⟨126, true, (289587/1000000)⟩⟩, ⟨.polynomial 60, [74, 27, 71, 38, 29], ⟨456, true, (108029/1000000)⟩⟩, ⟨.polynomial 45, [20, 68, 82, 48, 18], ⟨17, true, (138877/1000000)⟩⟩, ⟨.polynomial 15, [9, 12, 82, 79, 59], ⟨129, true, (2066/15625)⟩⟩, ⟨.polynomial 17, [80, 66, 79, 5, 27], ⟨479, true, (26729/200000)⟩⟩]
def state52 : List Endpoint := [⟨479, true, (26729/200000)⟩, ⟨129, true, (2066/15625)⟩, ⟨17, true, (138877/1000000)⟩, ⟨456, true, (108029/1000000)⟩, ⟨126, true, (289587/1000000)⟩, ⟨14, true, (192113/500000)⟩, ⟨469, true, (5451/31250)⟩, ⟨358, true, (6267/40000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 68, [67, 41, 80, 86, 16, 44, 61], ⟨267, true, (48821/250000)⟩⟩, ⟨.polynomial 46, [39, 3, 16, 24, 80, 86, 35], ⟨47, true, (75647/250000)⟩⟩, ⟨.polynomial 18, [43, 77, 84, 90, 88, 10, 57], ⟨26, true, (687/3125)⟩⟩, ⟨.polynomial 47, [11, 45, 78, 42, 23, 18, 38], ⟨256, true, (152779/1000000)⟩⟩, ⟨.polynomial 61, [80, 90, 44, 82, 40, 7, 66], ⟨146, true, (132861/1000000)⟩⟩, ⟨.polynomial 66, [46, 74, 86, 7, 16, 78, 66], ⟨127, true, (178203/1000000)⟩⟩, ⟨.polynomial 48, [24, 74, 4, 36, 29, 78, 28], ⟨68, true, (2069/10000)⟩⟩, ⟨.polynomial 62, [96, 74, 31, 87, 4, 76, 56], ⟨79, true, (101667/1000000)⟩⟩]
def state53 : List Endpoint := [⟨79, true, (101667/1000000)⟩, ⟨68, true, (2069/10000)⟩, ⟨127, true, (178203/1000000)⟩, ⟨146, true, (132861/1000000)⟩, ⟨256, true, (152779/1000000)⟩, ⟨26, true, (687/3125)⟩, ⟨47, true, (75647/250000)⟩, ⟨267, true, (48821/250000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨79, true, (101667/1000000)⟩, ⟨68, true, (2069/10000)⟩, ⟨127, true, (178203/1000000)⟩, ⟨146, true, (132861/1000000)⟩, ⟨256, true, (152779/1000000)⟩, ⟨26, true, (687/3125)⟩, ⟨47, true, (75647/250000)⟩, ⟨267, true, (48821/250000)⟩, ⟨479, true, (26729/200000)⟩, ⟨129, true, (2066/15625)⟩, ⟨17, true, (138877/1000000)⟩, ⟨456, true, (108029/1000000)⟩, ⟨126, true, (289587/1000000)⟩, ⟨14, true, (192113/500000)⟩, ⟨358, true, (6267/40000)⟩, ⟨235, true, (156511/1000000)⟩, ⟨123, true, (57999/500000)⟩, ⟨234, true, (56197/500000)⟩, ⟨145, true, (10349/31250)⟩, ⟨34, true, (823/2000)⟩, ⟨457, true, (9073/62500)⟩, ⟨37, true, (190183/500000)⟩, ⟨47, false, (98917/200000)⟩, ⟨27, false, (11117/25000)⟩, ⟨67, false, (415177/1000000)⟩, ⟨478, false, (254241/500000)⟩, ⟨126, false, (593737/1000000)⟩, ⟨137, true, (39113/200000)⟩, ⟨26, false, (117543/250000)⟩, ⟨149, false, (494897/1000000)⟩, ⟨145, false, (494897/1000000)⟩, ⟨345, false, (116101/250000)⟩, ⟨129, false, (64118433443/125000000000)⟩, ⟨249, false, (87173/100000)⟩, ⟨124, false, (84701429837/100000000000)⟩, ⟨245, false, (332994207711/500000000000)⟩, ⟨59, false, (80588508091/125000000000)⟩, ⟨49, false, (16507309687/20000000000)⟩, ⟨35, false, (865929/1000000)⟩, ⟨34, false, (192842413527/250000000000)⟩, ⟨29, false, (4202138453/7812500000)⟩, ⟨28, false, (45206315263/100000000000)⟩, ⟨24, false, (164042968017/250000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (133899/250000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (505103/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (133899/250000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 18, 20, 23, 26, 27, 31, 34, 35, 37, 56, 57, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.polynomial 24, [5, 62, 58], ⟨24, true, (5073/12500)⟩⟩, ⟨.polynomial 49, [63, 2, 49], ⟨48, true, (3929/10000)⟩⟩, ⟨.polynomial 26, [8, 2, 10], ⟨49, true, (5379/10000)⟩⟩, ⟨.polynomial 50, [64, 13, 50], ⟨15, true, (324877/1000000)⟩⟩, ⟨.polynomial 67, [62, 16, 7], ⟨124, true, (64431/125000)⟩⟩, ⟨.polynomial 51, [38, 61, 13], ⟨247, false, (129017/200000)⟩⟩, ⟨.polynomial 28, [13, 62, 49], ⟨269, true, (95321/250000)⟩⟩, ⟨.polynomial 63, [61, 58, 18], ⟨345, true, (294029/1000000)⟩⟩]
def state54 : List Endpoint := [⟨345, true, (294029/1000000)⟩, ⟨269, true, (95321/250000)⟩, ⟨247, false, (129017/200000)⟩, ⟨124, true, (64431/125000)⟩, ⟨15, true, (324877/1000000)⟩, ⟨49, true, (5379/10000)⟩, ⟨48, true, (3929/10000)⟩, ⟨24, true, (5073/12500)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 52, [6, 50], ⟨248, true, (70443/500000)⟩⟩, ⟨.polynomial 53, [30, 33], ⟨36, true, (225997/1000000)⟩⟩, ⟨.polynomial 31, [6], ⟨13, true, (324877/1000000)⟩⟩, ⟨.polynomial 32, [29], ⟨134, false, (20901/31250)⟩⟩, ⟨.polynomial 33, [4], ⟨135, false, (705971/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [55, 71, 75, 18, 2, 29, 1], ⟨136, false, (208379/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [56, 72, 76, 19, 11, 71], ⟨469, true, (87299/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [57, 73, 77, 20, 25, 17, 64], ⟨167, true, (55789/500000)⟩⟩]
def state55 : List Endpoint := [⟨167, true, (55789/500000)⟩, ⟨469, true, (87299/500000)⟩, ⟨136, false, (208379/500000)⟩, ⟨135, false, (705971/1000000)⟩, ⟨134, false, (20901/31250)⟩, ⟨13, true, (324877/1000000)⟩, ⟨36, true, (225997/1000000)⟩, ⟨248, true, (70443/500000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [55, 70, 78, 6, 12, 68, 34], ⟨156, true, (2817/8000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [53, 63, 17, 78, 22, 21, 10], ⟨267, true, (97707/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [54, 64, 18, 79, 80, 29, 3], ⟨467, true, (5357/50000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [54, 30, 23, 77, 78, 72, 33], ⟨368, true, (101891/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,7, false⟩, [14, 1, 2, 78, 43, 42], ⟨67, false, (207497/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,9, false⟩, [54, 6, 14, 79, 54], ⟨269, false, (151033/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 1,9, false⟩, [55, 7, 15, 80, 54, 51], ⟨169, false, (450329/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,2, true⟩, [1, 66, 79, 5, 51, 63], ⟨27, false, (111163/250000)⟩⟩]
def state56 : List Endpoint := [⟨27, false, (111163/250000)⟩, ⟨169, false, (450329/1000000)⟩, ⟨269, false, (151033/250000)⟩, ⟨67, false, (207497/500000)⟩, ⟨368, true, (101891/1000000)⟩, ⟨467, true, (5357/50000)⟩, ⟨267, true, (97707/500000)⟩, ⟨156, true, (2817/8000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(2,6,9), 7, 0,4, true⟩, [2, 67, 80, 6, 23, 86, 61], ⟨47, false, (494461/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,9, false⟩, [3, 68, 81, 7, 82, 10], ⟨479, true, (133711/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [57, 37, 77, 80, 15, 39, 22], ⟨16, true, (168381/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [57, 74, 76, 47, 46, 91, 16], ⟨37, true, (23797/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [58, 75, 77, 48, 45, 43, 44], ⟨237, true, (121741/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,5, true⟩, [59, 76, 78, 49, 21, 16], ⟨357, false, (385389/1000000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 2,3, false⟩, [55, 74, 78, 11, 47, 1, 89], ⟨236, true, (101803/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [8, 74, 76, 15, 49, 42, 81], ⟨457, true, (145289/1000000)⟩⟩]
def state57 : List Endpoint := [⟨457, true, (145289/1000000)⟩, ⟨236, true, (101803/1000000)⟩, ⟨357, false, (385389/1000000)⟩, ⟨237, true, (121741/1000000)⟩, ⟨37, true, (23797/62500)⟩, ⟨16, true, (168381/500000)⟩, ⟨479, true, (133711/1000000)⟩, ⟨47, false, (494461/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 1, [22, 94, 86], ⟨34, true, (411997/1000000)⟩⟩, ⟨.polynomial 35, [39, 33, 7], ⟨49, true, (268983/500000)⟩⟩, ⟨.polynomial 64, [16, 90, 77], ⟨269, true, (190707/500000)⟩⟩, ⟨.polynomial 37, [3, 84, 82], ⟨145, true, (331289/1000000)⟩⟩, ⟨.polynomial 40, [102, 27, 35, 95, 77], ⟨234, true, (56237/500000)⟩⟩, ⟨.polynomial 6, [36, 46, 102, 94, 71], ⟨29, true, (139553/1000000)⟩⟩, ⟨.polynomial 56, [104, 90, 27, 53, 76], ⟨123, true, (116241/1000000)⟩⟩, ⟨.polynomial 57, [28, 53, 102, 91, 77], ⟨138, true, (116303/1000000)⟩⟩]
def state58 : List Endpoint := [⟨138, true, (116303/1000000)⟩, ⟨123, true, (116241/1000000)⟩, ⟨29, true, (139553/1000000)⟩, ⟨234, true, (56237/500000)⟩, ⟨145, true, (331289/1000000)⟩, ⟨269, true, (190707/500000)⟩, ⟨49, true, (268983/500000)⟩, ⟨34, true, (411997/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨138, true, (116303/1000000)⟩, ⟨123, true, (116241/1000000)⟩, ⟨29, true, (139553/1000000)⟩, ⟨234, true, (56237/500000)⟩, ⟨145, true, (331289/1000000)⟩, ⟨269, true, (190707/500000)⟩, ⟨49, true, (268983/500000)⟩, ⟨34, true, (411997/1000000)⟩, ⟨457, true, (145289/1000000)⟩, ⟨236, true, (101803/1000000)⟩, ⟨357, false, (385389/1000000)⟩, ⟨37, true, (23797/62500)⟩, ⟨16, true, (168381/500000)⟩, ⟨47, false, (494461/1000000)⟩, ⟨27, false, (111163/250000)⟩, ⟨269, false, (151033/250000)⟩, ⟨67, false, (207497/500000)⟩, ⟨368, true, (101891/1000000)⟩, ⟨156, true, (2817/8000)⟩, ⟨136, false, (208379/500000)⟩, ⟨135, false, (705971/1000000)⟩, ⟨134, false, (20901/31250)⟩, ⟨13, true, (324877/1000000)⟩, ⟨345, true, (294029/1000000)⟩, ⟨124, true, (64431/125000)⟩, ⟨15, true, (324877/1000000)⟩, ⟨24, true, (5073/12500)⟩, ⟨146, true, (132861/1000000)⟩, ⟨47, true, (75647/250000)⟩, ⟨478, false, (254241/500000)⟩, ⟨126, false, (593737/1000000)⟩, ⟨137, true, (39113/200000)⟩, ⟨149, false, (494897/1000000)⟩, ⟨145, false, (494897/1000000)⟩, ⟨345, false, (116101/250000)⟩, ⟨129, false, (64118433443/125000000000)⟩, ⟨249, false, (87173/100000)⟩, ⟨245, false, (332994207711/500000000000)⟩, ⟨59, false, (80588508091/125000000000)⟩, ⟨49, false, (16507309687/20000000000)⟩, ⟨35, false, (865929/1000000)⟩, ⟨34, false, (192842413527/250000000000)⟩, ⟨24, false, (164042968017/250000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (133899/250000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (505103/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (133899/250000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 16, 18, 19, 20, 23, 26, 27, 28, 29, 32, 35, 36, 39, 43, 46, 65, 66, 67, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.polynomial 58, [1, 51, 9, 52, 19], ⟨235, true, (156771/1000000)⟩⟩, ⟨.polynomial 42, [53, 18, 52, 1, 20], ⟨358, true, (78449/500000)⟩⟩, ⟨.polynomial 11, [64, 59, 8, 60, 44], ⟨469, true, (174607/1000000)⟩⟩, ⟨.polynomial 44, [25, 7, 28, 58, 23], ⟨14, true, (192447/500000)⟩⟩, ⟨.polynomial 60, [58, 22, 55, 31, 23], ⟨456, true, (4329/40000)⟩⟩, ⟨.polynomial 45, [16, 52, 66, 36, 15], ⟨17, true, (139073/1000000)⟩⟩, ⟨.polynomial 17, [63, 49, 62, 3, 21], ⟨479, true, (133713/1000000)⟩⟩, ⟨.polynomial 68, [50, 33, 63, 69, 12, 35, 46], ⟨267, true, (98019/500000)⟩⟩]
def state59 : List Endpoint := [⟨267, true, (98019/500000)⟩, ⟨479, true, (133713/1000000)⟩, ⟨17, true, (139073/1000000)⟩, ⟨456, true, (4329/40000)⟩, ⟨14, true, (192447/500000)⟩, ⟨469, true, (174607/1000000)⟩, ⟨358, true, (78449/500000)⟩, ⟨235, true, (156771/1000000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 46, [31, 2, 12, 19, 63, 69, 28], ⟨47, true, (60627/200000)⟩⟩, ⟨.polynomial 18, [35, 60, 67, 72, 71, 8, 43], ⟨26, true, (219923/1000000)⟩⟩, ⟨.polynomial 47, [9, 37, 61, 34, 19, 14, 31], ⟨256, true, (153239/1000000)⟩⟩, ⟨.polynomial 61, [63, 73, 36, 65, 33, 6, 51], ⟨146, true, (133017/1000000)⟩⟩, ⟨.polynomial 66, [38, 57, 69, 6, 14, 61, 51], ⟨127, true, (178391/1000000)⟩⟩, ⟨.polynomial 62, [77, 56, 25, 69, 3, 58, 43], ⟨79, true, (101763/1000000)⟩⟩, ⟨.polynomial 24, [4, 76, 72], ⟨24, true, (405923/1000000)⟩⟩, ⟨.polynomial 26, [6, 1, 8], ⟨49, true, (538611/1000000)⟩⟩]
def state60 : List Endpoint := [⟨49, true, (538611/1000000)⟩, ⟨24, true, (405923/1000000)⟩, ⟨79, true, (101763/1000000)⟩, ⟨127, true, (178391/1000000)⟩, ⟨146, true, (133017/1000000)⟩, ⟨256, true, (153239/1000000)⟩, ⟨26, true, (219923/1000000)⟩, ⟨47, true, (60627/200000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 50, [77, 10, 63], ⟨15, true, (325073/1000000)⟩⟩, ⟨.polynomial 51, [53, 73, 10], ⟨247, false, (645017/1000000)⟩⟩, ⟨.polynomial 28, [10, 74, 61], ⟨269, true, (191019/500000)⟩⟩, ⟨.polynomial 63, [73, 70, 14], ⟨345, true, (11769/40000)⟩⟩, ⟨.polynomial 53, [31, 36], ⟨36, true, (113147/500000)⟩⟩, ⟨.polynomial 31, [4], ⟨13, true, (325073/1000000)⟩⟩, ⟨.polynomial 32, [26], ⟨134, false, (668711/1000000)⟩⟩, ⟨.polynomial 33, [3], ⟨135, false, (28231/40000)⟩⟩]
def state61 : List Endpoint := [⟨135, false, (28231/40000)⟩, ⟨134, false, (668711/1000000)⟩, ⟨13, true, (325073/1000000)⟩, ⟨36, true, (113147/500000)⟩, ⟨345, true, (11769/40000)⟩, ⟨269, true, (191019/500000)⟩, ⟨247, false, (645017/1000000)⟩, ⟨15, true, (325073/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [66, 82, 86, 14, 2, 25, 1], ⟨136, false, (416609/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [67, 83, 87, 15, 9, 82], ⟨469, true, (174699/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [68, 84, 88, 16, 20, 13, 75], ⟨167, true, (6977/62500)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [68, 81, 89, 6, 10, 79, 31], ⟨156, true, (176139/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [66, 74, 14, 89, 90, 23, 2], ⟨467, true, (26797/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [66, 24, 18, 87, 88, 82, 27], ⟨368, true, (50961/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,7, false⟩, [12, 1, 22, 88, 44, 43], ⟨67, false, (103723/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,9, false⟩, [67, 5, 12, 89, 67], ⟨269, false, (604031/1000000)⟩⟩]
def state62 : List Endpoint := [⟨269, false, (604031/1000000)⟩, ⟨67, false, (103723/250000)⟩, ⟨368, true, (50961/500000)⟩, ⟨467, true, (26797/250000)⟩, ⟨156, true, (176139/500000)⟩, ⟨167, true, (6977/62500)⟩, ⟨469, true, (174699/1000000)⟩, ⟨136, false, (416609/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨269, false, (604031/1000000)⟩, ⟨67, false, (103723/250000)⟩, ⟨368, true, (50961/500000)⟩, ⟨467, true, (26797/250000)⟩, ⟨156, true, (176139/500000)⟩, ⟨167, true, (6977/62500)⟩, ⟨469, true, (174699/1000000)⟩, ⟨136, false, (416609/1000000)⟩, ⟨135, false, (28231/40000)⟩, ⟨134, false, (668711/1000000)⟩, ⟨13, true, (325073/1000000)⟩, ⟨36, true, (113147/500000)⟩, ⟨345, true, (11769/40000)⟩, ⟨269, true, (191019/500000)⟩, ⟨15, true, (325073/1000000)⟩, ⟨24, true, (405923/1000000)⟩, ⟨79, true, (101763/1000000)⟩, ⟨146, true, (133017/1000000)⟩, ⟨47, true, (60627/200000)⟩, ⟨267, true, (98019/500000)⟩, ⟨456, true, (4329/40000)⟩, ⟨14, true, (192447/500000)⟩, ⟨235, true, (156771/1000000)⟩, ⟨123, true, (116241/1000000)⟩, ⟨234, true, (56237/500000)⟩, ⟨145, true, (331289/1000000)⟩, ⟨34, true, (411997/1000000)⟩, ⟨457, true, (145289/1000000)⟩, ⟨478, false, (254241/500000)⟩, ⟨126, false, (593737/1000000)⟩, ⟨137, true, (39113/200000)⟩, ⟨149, false, (494897/1000000)⟩, ⟨145, false, (494897/1000000)⟩, ⟨345, false, (116101/250000)⟩, ⟨129, false, (64118433443/125000000000)⟩, ⟨249, false, (87173/100000)⟩, ⟨245, false, (332994207711/500000000000)⟩, ⟨35, false, (865929/1000000)⟩, ⟨34, false, (192842413527/250000000000)⟩, ⟨24, false, (164042968017/250000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (133899/250000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (505103/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (133899/250000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 18, 20, 23, 24, 27, 28, 31, 33, 35, 36, 39, 40, 61, 62, 63, 64, 65, 66, 67, 68, 69, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 1,9, false⟩, [35, 6, 13, 55, 34, 31], ⟨169, false, (225157/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,9, false⟩, [1, 41, 54, 20, 55, 7], ⟨479, true, (133749/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [35, 22, 50, 53, 12, 23, 16], ⟨16, true, (84263/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [35, 47, 49, 30, 29, 63, 13], ⟨37, true, (47621/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [36, 48, 50, 31, 28, 26, 27], ⟨237, true, (7619/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [37, 49, 51, 32, 38, 14], ⟨347, false, (31541/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,5, true⟩, [38, 50, 52, 33, 18, 14], ⟨357, false, (38523/100000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 2,3, false⟩, [35, 48, 52, 10, 31, 2, 63], ⟨236, true, (12731/125000)⟩⟩]
def state63 : List Endpoint := [⟨236, true, (12731/125000)⟩, ⟨357, false, (38523/100000)⟩, ⟨347, false, (31541/62500)⟩, ⟨237, true, (7619/62500)⟩, ⟨37, true, (47621/125000)⟩, ⟨16, true, (84263/250000)⟩, ⟨479, true, (133749/1000000)⟩, ⟨169, false, (225157/500000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [7, 48, 50, 13, 33, 28, 55], ⟨457, true, (36339/250000)⟩⟩, ⟨.polynomial 69, [24, 45], ⟨25, true, (259761/1000000)⟩⟩, ⟨.polynomial 1, [21, 69, 61], ⟨34, true, (206147/500000)⟩⟩, ⟨.polynomial 35, [29, 27, 9], ⟨49, true, (538647/1000000)⟩⟩, ⟨.polynomial 37, [3, 58, 56], ⟨145, true, (82839/250000)⟩⟩, ⟨.polynomial 70, [16, 58, 54], ⟨478, true, (73297/250000)⟩⟩, ⟨.polynomial 56, [76, 63, 24, 36, 51], ⟨123, true, (58187/500000)⟩⟩, ⟨.polynomial 58, [0, 63, 7, 64, 22], ⟨235, true, (78457/500000)⟩⟩]
def state64 : List Endpoint := [⟨235, true, (78457/500000)⟩, ⟨123, true, (58187/500000)⟩, ⟨478, true, (73297/250000)⟩, ⟨145, true, (82839/250000)⟩, ⟨49, true, (538647/1000000)⟩, ⟨34, true, (206147/500000)⟩, ⟨25, true, (259761/1000000)⟩, ⟨457, true, (36339/250000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 11, [75, 70, 4, 71, 55], ⟨469, true, (10919/62500)⟩⟩, ⟨.polynomial 44, [27, 4, 31, 69, 25], ⟨14, true, (24079/62500)⟩⟩, ⟨.polynomial 60, [69, 22, 66, 35, 25], ⟨456, true, (27083/250000)⟩⟩, ⟨.polynomial 45, [15, 63, 77, 49, 12], ⟨17, true, (139183/1000000)⟩⟩, ⟨.polynomial 17, [74, 60, 73, 3, 20], ⟨479, true, (107/800)⟩⟩, ⟨.polynomial 46, [33, 1, 8, 17, 73, 79, 29], ⟨47, true, (303441/1000000)⟩⟩, ⟨.polynomial 18, [37, 70, 77, 82, 81, 6, 55], ⟨26, true, (3437/15625)⟩⟩, ⟨.polynomial 48, [12, 64, 1, 25, 19, 68, 17], ⟨68, true, (207469/1000000)⟩⟩]
def state65 : List Endpoint := [⟨68, true, (207469/1000000)⟩, ⟨26, true, (3437/15625)⟩, ⟨47, true, (303441/1000000)⟩, ⟨479, true, (107/800)⟩, ⟨17, true, (139183/1000000)⟩, ⟨456, true, (27083/250000)⟩, ⟨14, true, (24079/62500)⟩, ⟨469, true, (10919/62500)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨68, true, (207469/1000000)⟩, ⟨26, true, (3437/15625)⟩, ⟨47, true, (303441/1000000)⟩, ⟨479, true, (107/800)⟩, ⟨17, true, (139183/1000000)⟩, ⟨456, true, (27083/250000)⟩, ⟨14, true, (24079/62500)⟩, ⟨478, true, (73297/250000)⟩, ⟨145, true, (82839/250000)⟩, ⟨25, true, (259761/1000000)⟩, ⟨457, true, (36339/250000)⟩, ⟨37, true, (47621/125000)⟩, ⟨16, true, (84263/250000)⟩, ⟨67, false, (103723/250000)⟩, ⟨126, false, (593737/1000000)⟩, ⟨145, false, (494897/1000000)⟩, ⟨345, false, (116101/250000)⟩, ⟨34, false, (192842413527/250000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (133899/250000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked66 : references state65 [0, 1, 2, 3, 4, 5, 6, 10, 11, 14, 15, 20, 21, 25, 53, 56, 57, 62, 64, 66, 67, 68, 69, 70, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 85, 86] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.polynomial 62, [35, 18, 12, 28, 1, 19, 14], ⟨79, true, (20363/200000)⟩⟩, ⟨.polynomial 24, [2, 35, 31], ⟨24, true, (25373/62500)⟩⟩, ⟨.polynomial 49, [36, 2, 24], ⟨48, true, (393469/1000000)⟩⟩, ⟨.polynomial 26, [5, 2, 6], ⟨49, true, (269503/500000)⟩⟩, ⟨.polynomial 50, [37, 8, 25], ⟨15, true, (325183/1000000)⟩⟩, ⟨.polynomial 63, [32, 29, 10], ⟨345, true, (73583/250000)⟩⟩, ⟨.polynomial 71, [29, 9, 25], ⟨149, true, (1279/4000)⟩⟩, ⟨.polynomial 53, [18, 20], ⟨36, true, (226461/1000000)⟩⟩]
def state66 : List Endpoint := [⟨36, true, (226461/1000000)⟩, ⟨149, true, (1279/4000)⟩, ⟨345, true, (73583/250000)⟩, ⟨15, true, (325183/1000000)⟩, ⟨49, true, (269503/500000)⟩, ⟨48, true, (393469/1000000)⟩, ⟨24, true, (25373/62500)⟩, ⟨79, true, (20363/200000)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 31, [3], ⟨13, true, (325183/1000000)⟩⟩, ⟨.polynomial 32, [17], ⟨134, false, (167161/250000)⟩⟩, ⟨.polynomial 33, [4], ⟨135, false, (176417/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [28, 38, 45, 3, 6, 36, 19], ⟨156, true, (352363/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [28, 17, 36, 39, 3, 18, 7], ⟨16, true, (168607/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [28, 34, 36, 23, 11, 22, 48], ⟨27, true, (183149/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,5, true⟩, [29, 35, 37, 24, 8, 3], ⟨357, false, (385143/1000000)⟩⟩]
def state67 : List Endpoint := [⟨357, false, (385143/1000000)⟩, ⟨27, true, (183149/1000000)⟩, ⟨16, true, (168607/500000)⟩, ⟨156, true, (352363/1000000)⟩, ⟨135, false, (176417/250000)⟩, ⟨134, false, (167161/250000)⟩, ⟨13, true, (325183/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-393469/1000000),[])]
def factor3 : Polynomial := [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12]), ((-269503/500000),[])]
def factor4 : Polynomial := [(1,[5]), (-1,[0]), ((-24079/62500),[])]
def factor5 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-347/500),[])]
def factor8 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor9 : Polynomial := [((176417/250000),[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])]
def factor10 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((167161/250000),[])]
def factor11 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-1279/4000),[])]
def factor12 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-168607/500000),[])]
def factor14 : Polynomial := [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6]), ((-352363/1000000),[])]
def factor15 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-73297/250000),[])]
def factor16 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-93/1000),[])]
def factor19 : Polynomial := [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2]), ((-93/1000),[])]
def factor20 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-207469/1000000),[])]
def factor21 : Polynomial := [(1,[5]),(-1,[3])]
def factor22 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
namespace CoordinateRelation26
def rel : Relation := Relation.quad (0,5,9,1) [7] false
end CoordinateRelation26
def factor26 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[5, 12]), ((-449/1000),[])]
namespace CoordinateRelation27
def rel : Relation := Relation.quad (4,5,1,8) [6, 7] false
end CoordinateRelation27
def factor27 : Polynomial := [(1,[4, 5]), (-1,[3, 4]), ((32/125),[]), (-1,[11]), (-1,[5, 10]), (1,[3, 10])]
namespace CoordinateRelation28
def rel : Relation := Relation.quad (4,5,7,8) [6] false
end CoordinateRelation28
def factor28 : Polynomial := [(1,[4, 9]), (-1,[3, 4]), (-1,[8]), ((551/1000),[]), (1,[8, 11]), (-1,[11]), (-1,[9, 10]), (1,[3, 10])]
namespace CoordinateRelation29
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation29
def factor29 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
namespace CoordinateRelation30
def terms : SignedPoly := earSupportTerms (5,7,0,2,3) true (107682129/100000000)
end CoordinateRelation30
def factor30 : Polynomial := [((-69167829/100000000),[2]), ((69167829/100000000),[1]), ((107682129/100000000),[2, 9]), ((-107682129/100000000),[1, 9])]
def factor31 : Polynomial := [(-1,[4, 9]), (-1,[5, 8]), (1,[4, 5]), (1,[8]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state67, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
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
  · have he := hb (⟨48, true, (393469/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((393469/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨49, true, (269503/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,9) true hs (by decide) (by decide +kernel)
    change (((269503/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (24079/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((24079/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨345, true, (73583/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change (((73583/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,5)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (167161/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((167161/250000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (1279/4000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((1279/4000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (168607/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((168607/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨156, true, (352363/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,6) true hs (by decide) (by decide +kernel)
    change (((352363/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,6)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (73297/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((73297/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (207469/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((207469/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,5,9,1) [7] false (by decide +kernel)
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
  · have hr := quad_cost_clause p.domain hs (4,5,1,8) [6, 7] false (by decide +kernel)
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
  · have hr := quad_cost_clause p.domain hs (4,5,7,8) [6] false (by decide +kernel)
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
  · have hr := signed_clause hs CoordinateRelation29.terms (by simpa [CoordinateRelation29.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation29.terms) hs (by decide +kernel) hr
    unfold factor29
    norm_num [CoordinateRelation29.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := ear_support_clause hs 5 7 0 2 3 true (3049/10000) (4279/10000) (3049/10000) (107682129/100000000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (5,7,0) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨57, true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (7,0,2) true (4279/10000) (183149/1000000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨27, true, (183149/1000000)⟩) (by decide +kernel)))
      (square_floor hs (0,2,3) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨23, true, (93/1000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation30.terms) hs (by decide +kernel) hr
    have hU := hb (⟨357, false, (385143/1000000)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,7)) ≤ (((385143/1000000):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds true (Bracket.eval W (2,3,5)) :=
      Bracket.read_sound (b := (2,3,5)) (sg := true) hs (by decide +kernel)
    have hy : 0 ≤ sgArea true (Bracket.eval W (2,3,5)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor30
    norm_num [CoordinateRelation30.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
  · have he := hb (⟨157, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,7)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]

def terminalBox : Box := [((64027/500000),(6657/15625)), ((67401/500000),(6647/12500)), ((135771/250000),(860447/1000000)), ((260517/500000),(24827/31250)), ((135771/250000),(85581/100000)), ((260517/500000),(25561/31250)), ((635339/1000000),(17209/20000)), ((671/2000),(15797/25000)), ((113687/500000),(28239/50000)), ((642333/1000000),(849109/1000000)), ((732953/1000000),1), ((64027/500000),(76187/200000)), ((67401/500000),(46377/100000)), ((167899/200000),1)]

def box0 : Box := [((63037/500000),(452389/1000000)), ((64141/500000),(546159/1000000)), ((133899/250000),(865929/1000000)), ((519477/1000000),(819669/1000000)), ((133899/250000),(865929/1000000)), ((255669/500000),(425519/500000)), ((627851/1000000),(21711/25000)), ((319819/1000000),(327851/500000)), ((10683/50000),(120749/200000)), ((597459/1000000),(27313/31250)), ((2249/3125),1), ((31519/250000),(201043/500000)), ((64141/500000),(58799/125000)), ((819543/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(63037/500000)⟩, ⟨1,1,true,(64141/500000)⟩, ⟨2,3,true,(519477/1000000)⟩, ⟨3,0,false,(452389/1000000)⟩, ⟨4,5,true,(255669/500000)⟩, ⟨5,12,true,(64141/500000)⟩, ⟨6,11,true,(31519/250000)⟩, ⟨7,12,false,(58799/125000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((63037/500000),(432313/1000000)), ((64141/500000),(546159/1000000)), ((133899/250000),(216479/250000)), ((519477/1000000),(805041/1000000)), ((133899/250000),(862987/1000000)), ((255669/500000),(823047/1000000)), ((627851/1000000),(863027/1000000)), ((319819/1000000),(327851/500000)), ((10683/50000),(120749/200000)), ((597459/1000000),(27313/31250)), ((720487/1000000),1), ((31519/250000),(201043/500000)), ((64141/500000),(58799/125000)), ((208033/250000),1)]
def cutGroup1 : List Cut := [⟨8,2,false,(216479/250000)⟩, ⟨8,10,true,(720487/1000000)⟩, ⟨9,4,false,(862987/1000000)⟩, ⟨10,3,false,(805041/1000000)⟩, ⟨11,5,false,(823047/1000000)⟩, ⟨11,13,true,(208033/250000)⟩, ⟨12,6,false,(863027/1000000)⟩, ⟨13,0,false,(432313/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((63037/500000),(432313/1000000)), ((64141/500000),(546159/1000000)), ((133899/250000),(216479/250000)), ((519477/1000000),(805041/1000000)), ((133899/250000),(862987/1000000)), ((64601/125000),(823047/1000000)), ((157149/250000),(863027/1000000)), ((41693/125000),(127501/200000)), ((219309/1000000),(29829/50000)), ((305189/500000),(873419/1000000)), ((720487/1000000),1), ((31519/250000),(201043/500000)), ((64141/500000),(58799/125000)), ((208033/250000),1)]
def cutGroup2 : List Cut := [⟨13,5,true,(64601/125000)⟩, ⟨14,7,false,(127501/200000)⟩, ⟨15,8,false,(29829/50000)⟩, ⟨16,9,false,(873419/1000000)⟩, ⟨17,9,true,(305189/500000)⟩, ⟨18,8,true,(219309/1000000)⟩, ⟨19,6,true,(157149/250000)⟩, ⟨20,7,true,(41693/125000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((63037/500000),(432313/1000000)), ((66717/500000),(67239/125000)), ((133899/250000),(863027/1000000)), ((519477/1000000),(805041/1000000)), ((540791/1000000),(862987/1000000)), ((519477/1000000),(823047/1000000)), ((157149/250000),(863027/1000000)), ((41693/125000),(127501/200000)), ((219309/1000000),(588513/1000000)), ((305189/500000),(873419/1000000)), ((720487/1000000),1), ((31519/250000),(193567/500000)), ((66717/500000),(58799/125000)), ((208033/250000),1)]
def cutGroup3 : List Cut := [⟨21,5,true,(519477/1000000)⟩, ⟨22,2,false,(863027/1000000)⟩, ⟨23,12,true,(66717/500000)⟩, ⟨24,1,true,(66717/500000)⟩, ⟨25,1,false,(67239/125000)⟩, ⟨26,4,true,(540791/1000000)⟩, ⟨27,11,false,(193567/500000)⟩, ⟨28,8,false,(588513/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31867/250000),(432313/1000000)), ((133701/1000000),(67239/125000)), ((540791/1000000),(863027/1000000)), ((103909/200000),(805041/1000000)), ((540791/1000000),(862987/1000000)), ((519477/1000000),(823047/1000000)), ((157149/250000),(863027/1000000)), ((41693/125000),(127501/200000)), ((219309/1000000),(588513/1000000)), ((642333/1000000),(873419/1000000)), ((720487/1000000),1), ((63757/500000),(193567/500000)), ((133701/1000000),(58167/125000)), ((208033/250000),1)]
def cutGroup4 : List Cut := [⟨29,2,true,(540791/1000000)⟩, ⟨30,9,true,(642333/1000000)⟩, ⟨0,0,true,(31867/250000)⟩, ⟨1,1,true,(133701/1000000)⟩, ⟨2,3,true,(103909/200000)⟩, ⟨5,12,true,(133701/1000000)⟩, ⟨6,11,true,(63757/500000)⟩, ⟨7,12,false,(58167/125000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((31867/250000),(428343/1000000)), ((133701/1000000),(67239/125000)), ((540791/1000000),(862737/1000000)), ((103909/200000),(795309/1000000)), ((540791/1000000),(42907/50000)), ((519477/1000000),(820117/1000000)), ((157149/250000),(13449/15625)), ((41693/125000),(127501/200000)), ((219309/1000000),(588513/1000000)), ((642333/1000000),(873419/1000000)), ((729049/1000000),1), ((63757/500000),(193567/500000)), ((133701/1000000),(58167/125000)), ((209809/250000),1)]
def cutGroup5 : List Cut := [⟨8,2,false,(862737/1000000)⟩, ⟨8,10,true,(729049/1000000)⟩, ⟨9,4,false,(42907/50000)⟩, ⟨10,3,false,(795309/1000000)⟩, ⟨11,5,false,(820117/1000000)⟩, ⟨11,13,true,(209809/250000)⟩, ⟨12,6,false,(13449/15625)⟩, ⟨13,0,false,(428343/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((25513/200000),(428343/1000000)), ((133701/1000000),(67239/125000)), ((540791/1000000),(862737/1000000)), ((103909/200000),(795309/1000000)), ((540791/1000000),(42907/50000)), ((103909/200000),(820117/1000000)), ((633791/1000000),(13449/15625)), ((167483/500000),(7909/12500)), ((226701/1000000),(588513/1000000)), ((642333/1000000),(435217/500000)), ((729049/1000000),1), ((63757/500000),(193567/500000)), ((133701/1000000),(58167/125000)), ((209809/250000),1)]
def cutGroup6 : List Cut := [⟨14,7,false,(7909/12500)⟩, ⟨16,9,false,(6973/8000)⟩, ⟨31,9,false,(435217/500000)⟩, ⟨18,8,true,(226701/1000000)⟩, ⟨19,6,true,(633791/1000000)⟩, ⟨20,7,true,(167483/500000)⟩, ⟨21,5,true,(103909/200000)⟩, ⟨32,0,true,(25513/200000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((25513/200000),(428343/1000000)), ((26857/200000),(266129/500000)), ((540791/1000000),(430363/500000)), ((103909/200000),(795309/1000000)), ((542339/1000000),(42907/50000)), ((103909/200000),(820117/1000000)), ((633791/1000000),(13449/15625)), ((167483/500000),(7909/12500)), ((226701/1000000),(565597/1000000)), ((642333/1000000),(435217/500000)), ((729049/1000000),1), ((25513/200000),(382207/1000000)), ((26857/200000),(58167/125000)), ((209809/250000),1)]
def cutGroup7 : List Cut := [⟨33,11,true,(25513/200000)⟩, ⟨22,2,false,(430363/500000)⟩, ⟨23,12,true,(26857/200000)⟩, ⟨24,1,true,(26857/200000)⟩, ⟨25,1,false,(266129/500000)⟩, ⟨26,4,true,(542339/1000000)⟩, ⟨27,11,false,(382207/1000000)⟩, ⟨28,8,false,(565597/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((128021/1000000),(428343/1000000)), ((67187/500000),(266129/500000)), ((542339/1000000),(860627/1000000)), ((260517/500000),(795309/1000000)), ((542339/1000000),(42907/50000)), ((103909/200000),(820117/1000000)), ((633791/1000000),(13449/15625)), ((167483/500000),(7909/12500)), ((226701/1000000),(565597/1000000)), ((642333/1000000),(435217/500000)), ((729049/1000000),1), ((128037/1000000),(382207/1000000)), ((67187/500000),(46377/100000)), ((209809/250000),1)]
def cutGroup8 : List Cut := [⟨29,2,true,(542339/1000000)⟩, ⟨0,0,true,(128021/1000000)⟩, ⟨1,1,true,(67187/500000)⟩, ⟨2,3,true,(260517/500000)⟩, ⟨5,12,true,(67187/500000)⟩, ⟨6,11,true,(128037/1000000)⟩, ⟨7,12,false,(46377/100000)⟩, ⟨8,2,false,(860627/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((128021/1000000),(6657/15625)), ((67187/500000),(266129/500000)), ((542339/1000000),(860627/1000000)), ((260517/500000),(24827/31250)), ((542339/1000000),(85581/100000)), ((20797/40000),(25561/31250)), ((633791/1000000),(17209/20000)), ((167483/500000),(7909/12500)), ((226701/1000000),(565597/1000000)), ((642333/1000000),(435217/500000)), ((732953/1000000),1), ((128037/1000000),(382207/1000000)), ((67187/500000),(46377/100000)), ((167899/200000),1)]
def cutGroup9 : List Cut := [⟨8,10,true,(732953/1000000)⟩, ⟨9,4,false,(85581/100000)⟩, ⟨10,3,false,(24827/31250)⟩, ⟨11,5,false,(25561/31250)⟩, ⟨11,13,true,(167899/200000)⟩, ⟨12,6,false,(17209/20000)⟩, ⟨13,0,false,(6657/15625)⟩, ⟨13,5,true,(20797/40000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((64027/500000),(6657/15625)), ((67187/500000),(266129/500000)), ((542339/1000000),(860627/1000000)), ((260517/500000),(24827/31250)), ((542339/1000000),(85581/100000)), ((260517/500000),(25561/31250)), ((635339/1000000),(17209/20000)), ((671/2000),(15797/25000)), ((113687/500000),(565597/1000000)), ((642333/1000000),(849109/1000000)), ((732953/1000000),1), ((64027/500000),(382207/1000000)), ((67187/500000),(46377/100000)), ((167899/200000),1)]
def cutGroup10 : List Cut := [⟨14,7,false,(15797/25000)⟩, ⟨31,9,false,(849109/1000000)⟩, ⟨18,8,true,(113687/500000)⟩, ⟨19,6,true,(635339/1000000)⟩, ⟨20,7,true,(671/2000)⟩, ⟨21,5,true,(260517/500000)⟩, ⟨32,0,true,(64027/500000)⟩, ⟨33,11,true,(64027/500000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def cutGroup11 : List Cut := [⟨22,2,false,(860447/1000000)⟩, ⟨23,12,true,(67401/500000)⟩, ⟨24,1,true,(67401/500000)⟩, ⟨25,1,false,(6647/12500)⟩, ⟨26,4,true,(135771/250000)⟩, ⟨27,11,false,(76187/200000)⟩, ⟨28,8,false,(28239/50000)⟩, ⟨29,2,true,(135771/250000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state67, e.Holds (areaVars W)) :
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
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 6)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hAEP hAQS hBEP hBFP hBQS hCFP
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
  have hb := seeds_hold p hbox hs
  have hstate0 := replayWithCorners_sound hs hx hr hb checked0
  have hstate1 := replayWithCorners_sound hs hx hr hstate0 checked1
  have hstate2 := replayWithCorners_sound hs hx hr hstate1 checked2
  have hstate3 := replayWithCorners_sound hs hx hr hstate2 checked3
  have hkept4 := retain_endpoints hstate3 retainChecked4
  have hstate4 := replayWithCorners_sound hs hx hr hkept4 checked4
  have hstate5 := replayWithCorners_sound hs hx hr hstate4 checked5
  have hstate6 := replayWithCorners_sound hs hx hr hstate5 checked6
  have hstate7 := replayWithCorners_sound hs hx hr hstate6 checked7
  have hstate8 := replayWithCorners_sound hs hx hr hstate7 checked8
  have hkept9 := retain_endpoints hstate8 retainChecked9
  have hstate9 := replayWithCorners_sound hs hx hr hkept9 checked9
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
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
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hkept28 := retain_endpoints hstate27 retainChecked28
  have hstate28 := replayWithCorners_sound hs hx hr hkept28 checked28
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
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hkept59 := retain_endpoints hstate58 retainChecked59
  have hstate59 := replayWithCorners_sound hs hx hr hkept59 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hkept63 := retain_endpoints hstate62 retainChecked63
  have hstate63 := replayWithCorners_sound hs hx hr hkept63 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hkept66 := retain_endpoints hstate65 retainChecked66
  have hstate66 := replayWithCorners_sound hs hx hr hkept66 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  exact coordinate_bounds p hbox hs hstate67


end Stage1

theorem bounds_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 6)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRmmpmppmp.bounds_hold p hc  hEHQ hAFP hAFQ hAEP hAQS hBEP hBFP hBQS
  have hbox := Stage0.phaseOne_box p hc hbox hEHQ hAFP hAFQ hAEP hAQS hBEP hBFP hBQS hCFP
  exact Stage1.phaseOne_box p hc hbox hEHQ hAFP hAFQ hAEP hAQS hBEP hBFP hBQS hCFP

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_SH.BoundsRmmpmppmpm
