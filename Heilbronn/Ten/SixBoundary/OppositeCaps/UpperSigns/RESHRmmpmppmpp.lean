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

/-! The scalar contradiction of the RE/SH route Rmmpmppmpp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_SH.Rmmpmppmpp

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

def facts : List SFact := [Bracket.fact (6,3,9) false, Bracket.fact (8,9,6) false, Bracket.fact (8,9,7) true, Bracket.fact (6,8,5) true, Bracket.fact (6,2,8) true, Bracket.fact (7,0,4) true, Bracket.fact (1,6,4) true, Bracket.fact (6,0,8) true, Bracket.fact (2,7,5) false, Bracket.fact (5,7,8) true, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,7,9) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (2,7,9) true, Bracket.fact (3,5,6) true] ++ base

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
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,7,9) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (2,7,9) true :: Bracket.fact (3,5,6) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) true hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) true hCFP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb17 := (Bracket.fact (6,8,5) true) :: (Bracket.fact (6,2,8) true) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (1,6,4) true) :: (Bracket.fact (6,0,8) true) :: (Bracket.fact (2,7,5) false) :: tb11
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨3, .hull 5, .central false, .hull 4, false, true⟩, ⟨4, .central false, .hull 3, .hull 4, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨3, .hull 6, .central false, .hull 4, false, true⟩, ⟨5, .hull 6, .central false, .hull 5, false, true⟩]) ht11 (by rfl)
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
  have hf19 : SFact.Holds W (Bracket.fact (6,3,9) false) :=
    Plucker.infer_sound (p := ⟨6,0,3,8,9⟩) ht19
      (by decide : Plucker.infer ⟨6,0,3,8,9⟩ tb19 = some (Bracket.fact (6,3,9) false))
  let tb20 := (Bracket.fact (6,3,9) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  exact ht20

def seeds : List Endpoint := [⟨189, false, (69/100)⟩, ⟨589, false, (170163276889/250000000000)⟩, ⟨158, false, (82930772191/100000000000)⟩, ⟨149, false, (258389/500000)⟩, ⟨148, false, (146015246063/200000000000)⟩, ⟨145, false, (258389/500000)⟩, ⟨359, false, (747281/1000000)⟩, ⟨135, false, (174219/200000)⟩, ⟨129, false, (66441568261/125000000000)⟩, ⟨259, false, (747281/1000000)⟩, ⟨125, false, (832408037689/1000000000000)⟩, ⟨249, false, (438093/500000)⟩, ⟨124, false, (87187853397/100000000000)⟩, ⟨245, false, (1699269837/2500000000)⟩, ⟨235, false, (747281/1000000)⟩, ⟨59, false, (654288605079/1000000000000)⟩, ⟨58, false, (437778704379/500000000000)⟩, ⟨49, false, (415568444633/500000000000)⟩, ⟨48, false, (36073/50000)⟩, ⟨35, false, (174219/200000)⟩, ⟨34, false, (39852218221/50000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (84902106803/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (279/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (241611/500000)⟩, ⟨345, true, (25781/200000)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (279/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨128, true, (70887670657/500000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (241611/500000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (265207/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRmmpmppmp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.2
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (5,8,9) false (170163276889/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmppmp.Stage1.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((170163276889/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (82930772191/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmppmp.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((82930772191/100000000000))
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
    cap_seed hs (4,5,1) true (258389/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmppmp.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((258389/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (747281/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmppmp.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((747281/1000000))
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
    cap_seed hs (2,5,1) true (832408037689/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmppmp.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((832408037689/1000000000000))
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
    cap_seed hs (2,3,5) true (747281/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmppmp.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((747281/1000000))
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
    cap_seed hs (0,5,8) false (437778704379/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmppmp.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((437778704379/500000000000))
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
    cap_seed hs (0,4,8) false (36073/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmppmp.Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((36073/50000))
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
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,8) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (241611/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmppmp.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-241611/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (25781/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmppmp.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-25781/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,8) false (70887670657/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmppmp.Stage1.terminalBox 2 1 8 true
              [(-1,[1, 11]), (-1,[5, 10]), (1,[1, 5])] ((-70887670657/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (241611/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmppmp.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-241611/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (5,1,8) 6
def clause : Clause := [[(1,[158]), (-1,[156]), (-1,[168]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,2,5,1⟩
def clause : Clause := [[(-1,[23, 135]), (1,[35, 123]), (-1,[13, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,2,5,1,8⟩
def clause : Clause := [[(1,[235, 138]), (-1,[123, 358]), (-1,[238, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,0,2,6,9⟩
def clause : Clause := [[(1,[24, 469]), (-1,[46, 249]), (-1,[49, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,0,3,4,1⟩
def clause : Clause := [[(-1,[35, 145]), (1,[45, 135]), (-1,[15, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,0,3,1,8⟩
def clause : Clause := [[(-1,[35, 158]), (-1,[15, 358]), (1,[58, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,3,1,6,8⟩
def clause : Clause := [[(1,[135, 568]), (-1,[356, 158]), (-1,[358, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,0,2,3,5⟩
def clause : Clause := [[(-1,[12, 135]), (1,[13, 125]), (-1,[15, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,0,2,4,5⟩
def clause : Clause := [[(-1,[12, 145]), (1,[14, 125]), (-1,[15, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,0,2,5,8⟩
def clause : Clause := [[(-1,[12, 158]), (-1,[15, 128]), (1,[18, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(-1,[134, 157]), (-1,[135, 147]), (1,[137, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨6,5,1,8,9⟩
def clause : Clause := [[(-1,[156, 689]), (-1,[568, 169]), (1,[569, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨7,4,5,1,8⟩
def clause : Clause := [[(1,[457, 178]), (-1,[147, 578]), (-1,[478, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨8,3,4,5,1⟩
def clause : Clause := [[(-1,[348, 158]), (1,[358, 148]), (-1,[138, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨8,5,1,6,9⟩
def clause : Clause := [[(-1,[158, 689]), (-1,[568, 189]), (1,[589, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨9,0,2,4,1⟩
def clause : Clause := [[(-1,[29, 149]), (1,[49, 129]), (-1,[19, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨9,2,4,6,7⟩
def clause : Clause := [[(-1,[249, 679]), (1,[269, 479]), (-1,[279, 469])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 0 3 5 1 6 8
def clause : Clause := [[(-1,[156, 38]), (-1,[168, 35]), (-1,[568, 13]), (1,[158, 36])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 5 0 4 1 6
def clause : Clause := [[(-1,[14, 356]), (1,[146, 35]), (-1,[16, 345]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 5 1 6 8 9
def clause : Clause := [[(1,[168, 359]), (-1,[689, 135]), (-1,[189, 356]), (-1,[169, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 4 1 2 6 7 9
def clause : Clause := [[(1,[267, 149]), (-1,[679, 124]), (-1,[279, 146]), (-1,[269, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 4 6 0 5 1 8
def clause : Clause := [[(-1,[15, 468]), (-1,[158, 46]), (-1,[18, 456]), (1,[58, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 4 7 0 5 1 8
def clause : Clause := [[(-1,[15, 478]), (1,[158, 47]), (-1,[18, 457]), (-1,[58, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 5 7 0 2 4 9
def clause : Clause := [[(-1,[24, 579]), (-1,[249, 57]), (1,[49, 257]), (-1,[29, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 1 8 0 4 5 6
def clause : Clause := [[(-1,[45, 168]), (-1,[456, 18]), (1,[56, 148]), (-1,[46, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 6 7 3 5 1 8
def clause : Clause := [[(-1,[135, 678]), (1,[158, 367]), (-1,[138, 567]), (-1,[358, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 6 8 0 3 5 1
def clause : Clause := [[(-1,[35, 168]), (1,[135, 68]), (-1,[15, 368]), (-1,[13, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 7 9 0 2 4 6
def clause : Clause := [[(-1,[24, 679]), (-1,[246, 79]), (-1,[46, 279]), (1,[26, 479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 8 9 3 5 1 6
def clause : Clause := [[(-1,[135, 689]), (-1,[156, 389]), (1,[136, 589]), (-1,[356, 189])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (-1,[279]), (1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (4,1,6,8)
def clause : Clause := [[(-1,[146]), (-1,[468]), (1,[148]), (-1,[168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (5,1,6,8)
def clause : Clause := [[(-1,[156]), (-1,[568]), (1,[158]), (-1,[168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [[(-1,[567]), (1,[578]), (-1,[568]), (-1,[678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (5,6,8,9)
def clause : Clause := [[(-1,[568]), (1,[589]), (-1,[569]), (-1,[689])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C45

namespace C46
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C46

namespace C47
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C47

namespace C48
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (4,1,8) 6
def clause : Clause := [[(1,[148]), (-1,[146]), (-1,[168]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (4,7,8) 6
def clause : Clause := [[(1,[478]), (-1,[467]), (-1,[678]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (4,8,9) 6
def clause : Clause := [[(1,[489]), (-1,[468]), (-1,[689]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (5,7,8) 6
def clause : Clause := [[(1,[578]), (-1,[567]), (-1,[678]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (5,8,9) 6
def clause : Clause := [[(1,[589]), (-1,[568]), (-1,[689]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨5,4,1,7,8⟩
def clause : Clause := [[(-1,[145, 578]), (1,[457, 158]), (-1,[458, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [[(-1,[13, 145]), (1,[14, 135]), (-1,[15, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨1,0,3,5,6⟩
def clause : Clause := [[(-1,[13, 156]), (-1,[15, 136]), (1,[16, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨1,0,3,5,8⟩
def clause : Clause := [[(-1,[13, 158]), (-1,[15, 138]), (1,[18, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨1,4,5,7,8⟩
def clause : Clause := [[(1,[145, 178]), (-1,[147, 158]), (-1,[148, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨8,3,1,6,9⟩
def clause : Clause := [[(-1,[138, 689]), (-1,[368, 189]), (1,[389, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 0 6 3 4 5 1
def clause : Clause := [[(-1,[345, 16]), (-1,[145, 36]), (-1,[135, 46]), (1,[134, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 3 4 0 5 1 8
def clause : Clause := [[(-1,[15, 348]), (-1,[158, 34]), (-1,[18, 345]), (1,[58, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 3 5 1 6 7 8
def clause : Clause := [[(-1,[167, 358]), (-1,[678, 135]), (-1,[178, 356]), (1,[168, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 3 1 0 2 4 6
def clause : Clause := [[(-1,[24, 136]), (-1,[246, 13]), (-1,[46, 123]), (1,[26, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 3 6 4 5 1 8
def clause : Clause := [[(-1,[145, 368]), (1,[158, 346]), (-1,[148, 356]), (-1,[458, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 4 1 3 5 6 8
def clause : Clause := [[(-1,[356, 148]), (1,[568, 134]), (-1,[368, 145]), (-1,[358, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 6 8 0 3 4 7
def clause : Clause := [[(-1,[34, 678]), (1,[347, 68]), (-1,[47, 368]), (-1,[37, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 6 9 3 5 1 8
def clause : Clause := [[(-1,[135, 689]), (1,[158, 369]), (-1,[138, 569]), (-1,[358, 169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 8 9 4 5 1 7
def clause : Clause := [[(-1,[145, 789]), (-1,[157, 489]), (-1,[147, 589]), (1,[457, 189])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.fan (3,5,7) 6
def clause : Clause := [[(1,[357]), (-1,[356]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.fan (3,5,9) 6
def clause : Clause := [[(1,[359]), (-1,[356]), (-1,[569]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨6,3,1,8,9⟩
def clause : Clause := [[(-1,[136, 689]), (-1,[368, 169]), (1,[369, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 4 1 3 5 6 7
def clause : Clause := [[(-1,[356, 147]), (1,[567, 134]), (-1,[367, 145]), (-1,[357, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 4 1 3 5 6 9
def clause : Clause := [[(-1,[356, 149]), (1,[569, 134]), (-1,[369, 145]), (-1,[359, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 6 8 4 5 1 7
def clause : Clause := [[(-1,[145, 678]), (-1,[157, 468]), (-1,[147, 568]), (1,[457, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [[(1,[134]), (-1,[346]), (-1,[146]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.fan (3,5,1) 6
def clause : Clause := [[(1,[135]), (-1,[356]), (-1,[156]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨5,3,4,1,8⟩
def clause : Clause := [[(1,[345, 158]), (-1,[135, 458]), (-1,[358, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨5,4,1,6,8⟩
def clause : Clause := [[(-1,[145, 568]), (1,[456, 158]), (-1,[458, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 0 8 3 4 5 1
def clause : Clause := [[(-1,[345, 18]), (-1,[145, 38]), (-1,[135, 48]), (1,[134, 58])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.six 4 6 0 3 5 1
def clause : Clause := [[(1,[35, 146]), (-1,[135, 46]), (-1,[15, 346]), (-1,[13, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.six 5 8 0 3 4 1
def clause : Clause := [[(-1,[34, 158]), (1,[134, 58]), (-1,[14, 358]), (-1,[13, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.six 5 8 4 1 6 9
def clause : Clause := [[(-1,[146, 589]), (-1,[169, 458]), (1,[469, 158]), (-1,[149, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.six 7 8 3 5 1 6
def clause : Clause := [[(-1,[135, 678]), (-1,[156, 378]), (1,[136, 578]), (-1,[356, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.affine (3,5,1,6)
def clause : Clause := [[(1,[135]), (-1,[136]), (-1,[356]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.plucker ⟨3,0,5,1,8⟩
def clause : Clause := [[(1,[35, 138]), (-1,[13, 358]), (-1,[38, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.plucker ⟨1,0,3,4,8⟩
def clause : Clause := [[(-1,[13, 148]), (-1,[14, 138]), (1,[18, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.plucker ⟨6,3,5,1,8⟩
def clause : Clause := [[(-1,[356, 168]), (1,[136, 568]), (-1,[368, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.plucker ⟨6,5,1,7,8⟩
def clause : Clause := [[(-1,[156, 678]), (1,[567, 168]), (-1,[568, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.plucker ⟨8,0,3,5,1⟩
def clause : Clause := [[(-1,[38, 158]), (1,[58, 138]), (-1,[18, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.plucker ⟨8,3,1,6,7⟩
def clause : Clause := [[(-1,[138, 678]), (-1,[368, 178]), (1,[378, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.six 3 1 5 6 7 8
def clause : Clause := [[(-1,[567, 138]), (-1,[678, 135]), (1,[578, 136]), (-1,[568, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    signed_clause hs C45.terms (by simpa [C45.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C46.terms (by
      have h := p.upper_area.1
      norm_num [C46.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C47.terms (by
      have h := p.upper_area.2
      norm_num [C47.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [11, 63, 40], ⟨269, false, (345093/500000)⟩⟩, ⟨.polynomial 1, [4, 44, 29], ⟨479, false, (165389/500000)⟩⟩, ⟨.polynomial 2, [4, 40, 35], ⟨168, false, (114327/250000)⟩⟩, ⟨.polynomial 3, [5, 40, 35], ⟨178, false, (114327/250000)⟩⟩, ⟨.polynomial 4, [85, 78, 83, 82, 25], ⟨13, true, (54547/500000)⟩⟩, ⟨.polynomial 5, [85, 64, 84, 67, 17], ⟨29, true, (51893/500000)⟩⟩, ⟨.polynomial 6, [87, 58, 1, 73, 25], ⟨123, true, (54517/500000)⟩⟩, ⟨.polynomial 7, [0, 57, 73, 59, 21], ⟨138, true, (49969/500000)⟩⟩]
def state0 : List Endpoint := [⟨138, true, (49969/500000)⟩, ⟨123, true, (54517/500000)⟩, ⟨29, true, (51893/500000)⟩, ⟨13, true, (54547/500000)⟩, ⟨178, false, (114327/250000)⟩, ⟨168, false, (114327/250000)⟩, ⟨479, false, (165389/500000)⟩, ⟨269, false, (345093/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [84, 70, 83, 71, 30], ⟨469, true, (5329/40000)⟩⟩, ⟨.polynomial 9, [87, 56, 83, 65, 16], ⟨45, true, (21117/100000)⟩⟩, ⟨.polynomial 10, [88, 46, 84, 60, 17], ⟨58, true, (226183/500000)⟩⟩, ⟨.polynomial 11, [62, 47, 61, 49, 18], ⟨568, true, (103879/1000000)⟩⟩, ⟨.polynomial 12, [91, 64, 86, 5, 22], ⟨13, true, (114081/1000000)⟩⟩, ⟨.polynomial 13, [92, 60, 87, 77, 23], ⟨14, true, (193133/1000000)⟩⟩, ⟨.polynomial 14, [93, 50, 88, 74, 24], ⟨18, true, (25011/200000)⟩⟩, ⟨.polynomial 15, [70, 52, 67, 58, 20], ⟨137, true, (105927/500000)⟩⟩]
def state1 : List Endpoint := [⟨137, true, (105927/500000)⟩, ⟨18, true, (25011/200000)⟩, ⟨14, true, (193133/1000000)⟩, ⟨13, true, (114081/1000000)⟩, ⟨568, true, (103879/1000000)⟩, ⟨58, true, (226183/500000)⟩, ⟨45, true, (21117/100000)⟩, ⟨469, true, (5329/40000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [54, 40, 4, 45, 13], ⟨569, true, (60057/500000)⟩⟩, ⟨.polynomial 17, [60, 49, 56, 54, 13], ⟨457, true, (113477/1000000)⟩⟩, ⟨.polynomial 18, [71, 54, 10, 63, 22], ⟨358, true, (50567/500000)⟩⟩, ⟨.polynomial 19, [55, 43, 7, 46, 20], ⟨168, true, (137403/1000000)⟩⟩, ⟨.polynomial 20, [14, 62, 89, 82, 37], ⟨129, true, (56247/500000)⟩⟩, ⟨.polynomial 21, [83, 46, 78, 12, 20], ⟨479, true, (22293/200000)⟩⟩, ⟨.polynomial 22, [60, 99, 2, 100, 10, 9, 24], ⟨36, true, (66729/500000)⟩⟩, ⟨.polynomial 23, [9, 74, 94, 79, 99, 75, 42], ⟨146, true, (54237/500000)⟩⟩]
def state2 : List Endpoint := [⟨146, true, (54237/500000)⟩, ⟨36, true, (66729/500000)⟩, ⟨479, true, (22293/200000)⟩, ⟨129, true, (56247/500000)⟩, ⟨168, true, (137403/1000000)⟩, ⟨358, true, (50567/500000)⟩, ⟨457, true, (113477/1000000)⟩, ⟨569, true, (60057/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [48, 76, 51, 75, 53, 5, 30], ⟨168, true, (158849/1000000)⟩⟩, ⟨.polynomial 25, [50, 89, 82, 1, 83, 68, 28], ⟨267, true, (156691/1000000)⟩⟩, ⟨.polynomial 26, [100, 67, 62, 102, 11, 72, 42], ⟨146, true, (116633/1000000)⟩⟩, ⟨.polynomial 27, [101, 66, 12, 9, 16, 70, 29], ⟨47, true, (161703/1000000)⟩⟩, ⟨.polynomial 28, [108, 59, 90, 101, 22, 10, 45], ⟨257, true, (123043/1000000)⟩⟩, ⟨.polynomial 29, [19, 4, 75, 14, 105, 65, 33], ⟨56, true, (3757/25000)⟩⟩, ⟨.polynomial 30, [82, 56, 22, 64, 11, 60, 32], ⟨367, true, (50187/500000)⟩⟩, ⟨.polynomial 31, [109, 6, 105, 80, 18, 19, 38], ⟨68, true, (70057/500000)⟩⟩]
def state3 : List Endpoint := [⟨68, true, (70057/500000)⟩, ⟨367, true, (50187/500000)⟩, ⟨56, true, (3757/25000)⟩, ⟨257, true, (123043/1000000)⟩, ⟨47, true, (161703/1000000)⟩, ⟨146, true, (116633/1000000)⟩, ⟨267, true, (156691/1000000)⟩, ⟨168, true, (158849/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [112, 57, 95, 100, 108, 89, 30], ⟨26, true, (130737/1000000)⟩⟩, ⟨.polynomial 33, [85, 57, 71, 81, 84, 60, 34], ⟨136, true, (34213/200000)⟩⟩, ⟨.polynomial 34, [1, 110, 97], ⟨24, true, (316737/1000000)⟩⟩, ⟨.polynomial 35, [12, 111, 89], ⟨34, true, (159729/500000)⟩⟩, ⟨.polynomial 36, [112, 4, 77], ⟨48, true, (163057/500000)⟩⟩, ⟨.polynomial 37, [9, 105, 15], ⟨49, true, (45771/125000)⟩⟩, ⟨.polynomial 38, [12, 95, 63], ⟨269, true, (342691/1000000)⟩⟩, ⟨.polynomial 39, [46, 23, 76], ⟨357, false, (566241/1000000)⟩⟩]
def state4 : List Endpoint := [⟨357, false, (566241/1000000)⟩, ⟨269, true, (342691/1000000)⟩, ⟨49, true, (45771/125000)⟩, ⟨48, true, (163057/500000)⟩, ⟨34, true, (159729/500000)⟩, ⟨24, true, (316737/1000000)⟩, ⟨136, true, (34213/200000)⟩, ⟨26, true, (130737/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨357, false, (566241/1000000)⟩, ⟨269, true, (342691/1000000)⟩, ⟨49, true, (45771/125000)⟩, ⟨48, true, (163057/500000)⟩, ⟨34, true, (159729/500000)⟩, ⟨24, true, (316737/1000000)⟩, ⟨136, true, (34213/200000)⟩, ⟨26, true, (130737/1000000)⟩, ⟨68, true, (70057/500000)⟩, ⟨367, true, (50187/500000)⟩, ⟨56, true, (3757/25000)⟩, ⟨257, true, (123043/1000000)⟩, ⟨47, true, (161703/1000000)⟩, ⟨146, true, (116633/1000000)⟩, ⟨267, true, (156691/1000000)⟩, ⟨168, true, (158849/1000000)⟩, ⟨36, true, (66729/500000)⟩, ⟨129, true, (56247/500000)⟩, ⟨358, true, (50567/500000)⟩, ⟨457, true, (113477/1000000)⟩, ⟨569, true, (60057/500000)⟩, ⟨137, true, (105927/500000)⟩, ⟨568, true, (103879/1000000)⟩, ⟨138, true, (49969/500000)⟩, ⟨123, true, (54517/500000)⟩, ⟨29, true, (51893/500000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (82930772191/100000000000)⟩, ⟨149, false, (258389/500000)⟩, ⟨145, false, (258389/500000)⟩, ⟨359, false, (747281/1000000)⟩, ⟨135, false, (174219/200000)⟩, ⟨129, false, (66441568261/125000000000)⟩, ⟨259, false, (747281/1000000)⟩, ⟨249, false, (438093/500000)⟩, ⟨124, false, (87187853397/100000000000)⟩, ⟨245, false, (1699269837/2500000000)⟩, ⟨235, false, (747281/1000000)⟩, ⟨59, false, (654288605079/1000000000000)⟩, ⟨58, false, (437778704379/500000000000)⟩, ⟨49, false, (415568444633/500000000000)⟩, ⟨48, false, (36073/50000)⟩, ⟨35, false, (174219/200000)⟩, ⟨34, false, (39852218221/50000000000)⟩, ⟨24, false, (84902106803/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨157, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (241611/500000)⟩, ⟨345, true, (25781/200000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (241611/500000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (265207/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 21, 22, 23, 24, 28, 32, 33, 34, 40, 42, 43, 45, 46, 47, 48, 49, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 62, 63, 64, 65, 66, 68, 71, 74, 75, 76, 77, 79, 81, 83, 84, 85, 86, 91, 92, 93, 94, 95, 96, 97, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 112, 113, 114, 116, 117, 118, 119, 121] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [19, 57, 54], ⟨145, true, (299477/1000000)⟩⟩, ⟨.polynomial 41, [14, 57, 16], ⟨148, true, (184241/500000)⟩⟩, ⟨.polynomial 42, [29, 24, 17], ⟨156, false, (28329/50000)⟩⟩, ⟨.polynomial 43, [54, 25, 51], ⟨578, true, (289879/1000000)⟩⟩, ⟨.polynomial 44, [26, 24, 50], ⟨589, true, (316993/1000000)⟩⟩, ⟨.polynomial 45, [85], ⟨13, true, (279/1000)⟩⟩, ⟨.polynomial 46, [5], ⟨134, false, (700523/1000000)⟩⟩, ⟨.polynomial 47, [69], ⟨345, false, (153/500)⟩⟩]
def state5 : List Endpoint := [⟨345, false, (153/500)⟩, ⟨134, false, (700523/1000000)⟩, ⟨13, true, (279/1000)⟩, ⟨589, true, (316993/1000000)⟩, ⟨578, true, (289879/1000000)⟩, ⟨156, false, (28329/50000)⟩, ⟨148, true, (184241/500000)⟩, ⟨145, true, (299477/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [52, 78, 89, 15, 33, 42], ⟨269, false, (622037/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [53, 79, 90, 16, 11, 78], ⟨469, true, (3629/25000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [53, 74, 91, 26, 87, 31, 67], ⟨167, true, (26717/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [53, 72, 21, 27, 14, 74, 70], ⟨468, true, (117887/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 5,1, false⟩, [53, 0, 20, 93, 92, 11, 65], ⟨156, true, (42059/125000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 5,7, false⟩, [54, 1, 21, 94, 92, 32, 9], ⟨567, true, (24471/200000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 5,9, false⟩, [55, 2, 22, 95, 92, 72, 9], ⟨569, true, (76133/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [54, 37, 23, 25, 100, 89, 88], ⟨236, true, (24553/200000)⟩⟩]
def state6 : List Endpoint := [⟨236, true, (24553/200000)⟩, ⟨569, true, (76133/500000)⟩, ⟨567, true, (24471/200000)⟩, ⟨156, true, (42059/125000)⟩, ⟨468, true, (117887/1000000)⟩, ⟨167, true, (26717/250000)⟩, ⟨469, true, (3629/25000)⟩, ⟨269, false, (622037/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [54, 66, 91, 95, 97, 76, 6], ⟨467, true, (100413/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [53, 77, 85, 87, 90, 80, 35], ⟨368, true, (2941/31250)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 1,9, false⟩, [52, 8, 19, 88, 50, 46], ⟨169, false, (14667/31250)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 0,1, true⟩, [52, 69, 86, 30, 103, 99, 95], ⟨17, true, (116147/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,5, false⟩, [11, 67, 87, 34, 92, 80, 78], ⟨457, true, (15101/125000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,9, false⟩, [12, 68, 88, 35, 90, 11], ⟨479, true, (125461/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [15, 35, 28, 86, 107, 27, 106], ⟨26, true, (29527/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,8, true⟩, [54, 10, 29, 84, 41, 76], ⟨568, true, (113157/1000000)⟩⟩]
def state7 : List Endpoint := [⟨568, true, (113157/1000000)⟩, ⟨26, true, (29527/200000)⟩, ⟨479, true, (125461/1000000)⟩, ⟨457, true, (15101/125000)⟩, ⟨17, true, (116147/1000000)⟩, ⟨169, false, (14667/31250)⟩, ⟨368, true, (2941/31250)⟩, ⟨467, true, (100413/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [24, 10, 33, 85, 87, 83, 79], ⟨468, true, (30887/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [54, 79, 82, 4, 29, 108, 19], ⟨37, true, (13261/40000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [55, 80, 83, 5, 18, 19], ⟨347, false, (251729/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,5, true⟩, [56, 81, 84, 6, 93, 58], ⟨357, false, (534371/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 5,8, false⟩, [57, 82, 85, 7, 87, 55], ⟨578, false, (102817/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 1,8, false⟩, [58, 83, 86, 8, 27, 82], ⟨178, true, (38241/200000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,3, false⟩, [27, 19, 16, 84, 104, 54, 14], ⟨237, true, (71673/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 1,8, true⟩, [58, 46, 7, 18, 58], ⟨168, false, (379679/1000000)⟩⟩]
def state8 : List Endpoint := [⟨168, false, (379679/1000000)⟩, ⟨237, true, (71673/500000)⟩, ⟨178, true, (38241/200000)⟩, ⟨578, false, (102817/200000)⟩, ⟨357, false, (534371/1000000)⟩, ⟨347, false, (251729/500000)⟩, ⟨37, true, (13261/40000)⟩, ⟨468, true, (30887/250000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨168, false, (379679/1000000)⟩, ⟨237, true, (71673/500000)⟩, ⟨178, true, (38241/200000)⟩, ⟨578, false, (102817/200000)⟩, ⟨357, false, (534371/1000000)⟩, ⟨347, false, (251729/500000)⟩, ⟨37, true, (13261/40000)⟩, ⟨468, true, (30887/250000)⟩, ⟨568, true, (113157/1000000)⟩, ⟨26, true, (29527/200000)⟩, ⟨479, true, (125461/1000000)⟩, ⟨17, true, (116147/1000000)⟩, ⟨169, false, (14667/31250)⟩, ⟨368, true, (2941/31250)⟩, ⟨467, true, (100413/1000000)⟩, ⟨569, true, (76133/500000)⟩, ⟨567, true, (24471/200000)⟩, ⟨156, true, (42059/125000)⟩, ⟨167, true, (26717/250000)⟩, ⟨469, true, (3629/25000)⟩, ⟨269, false, (622037/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (700523/1000000)⟩, ⟨13, true, (279/1000)⟩, ⟨145, true, (299477/1000000)⟩, ⟨269, true, (342691/1000000)⟩, ⟨47, true, (161703/1000000)⟩, ⟨146, true, (116633/1000000)⟩, ⟨129, true, (56247/500000)⟩, ⟨358, true, (50567/500000)⟩, ⟨137, true, (105927/500000)⟩, ⟨138, true, (49969/500000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (82930772191/100000000000)⟩, ⟨149, false, (258389/500000)⟩, ⟨145, false, (258389/500000)⟩, ⟨359, false, (747281/1000000)⟩, ⟨135, false, (174219/200000)⟩, ⟨259, false, (747281/1000000)⟩, ⟨249, false, (438093/500000)⟩, ⟨124, false, (87187853397/100000000000)⟩, ⟨235, false, (747281/1000000)⟩, ⟨59, false, (654288605079/1000000000000)⟩, ⟨58, false, (437778704379/500000000000)⟩, ⟨49, false, (415568444633/500000000000)⟩, ⟨48, false, (36073/50000)⟩, ⟨35, false, (174219/200000)⟩, ⟨24, false, (84902106803/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (241611/500000)⟩, ⟨345, true, (25781/200000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (241611/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (265207/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 17, 18, 19, 21, 22, 23, 24, 25, 26, 31, 33, 44, 45, 49, 50, 53, 55, 58, 59, 60, 61, 62, 63, 65, 66, 67, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 107, 108, 111, 113, 114, 115, 116, 117] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(5,7,8), 6, 0,3, false⟩, [3, 51, 8, 16, 79, 6, 78], ⟨36, true, (28079/125000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 2,3, false⟩, [4, 52, 9, 17, 74, 2, 73], ⟨236, true, (137729/1000000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 3,1, true⟩, [5, 53, 10, 18, 64, 32, 33], ⟨136, true, (5801/25000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 1,8, false⟩, [6, 54, 11, 19, 58, 5], ⟨168, true, (83817/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [16, 54, 56, 22, 28, 64, 62], ⟨457, true, (133913/1000000)⟩⟩, ⟨.polynomial 48, [14, 82, 75], ⟨24, true, (66727/200000)⟩⟩, ⟨.polynomial 49, [5, 83, 70], ⟨34, true, (51329/125000)⟩⟩, ⟨.polynomial 50, [33, 81, 17], ⟨49, true, (95041/250000)⟩⟩]
def state9 : List Endpoint := [⟨49, true, (95041/250000)⟩, ⟨34, true, (51329/125000)⟩, ⟨24, true, (66727/200000)⟩, ⟨457, true, (133913/1000000)⟩, ⟨168, true, (83817/500000)⟩, ⟨136, true, (5801/25000)⟩, ⟨236, true, (137729/1000000)⟩, ⟨36, true, (28079/125000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 51, [84, 19, 64], ⟨15, true, (302147/1000000)⟩⟩, ⟨.polynomial 52, [7, 77, 70], ⟨235, true, (323729/1000000)⟩⟩, ⟨.polynomial 53, [5, 67, 66], ⟨145, true, (319913/1000000)⟩⟩, ⟨.polynomial 54, [38, 18, 7], ⟨148, true, (81563/200000)⟩⟩, ⟨.polynomial 1, [69, 22, 64], ⟨149, true, (311461/1000000)⟩⟩, ⟨.polynomial 55, [27, 20, 64], ⟨478, true, (316961/1000000)⟩⟩, ⟨.polynomial 56, [21, 33, 63], ⟨489, true, (90427/250000)⟩⟩, ⟨.polynomial 57, [31, 23, 66], ⟨578, true, (5133/15625)⟩⟩]
def state10 : List Endpoint := [⟨578, true, (5133/15625)⟩, ⟨489, true, (90427/250000)⟩, ⟨478, true, (316961/1000000)⟩, ⟨149, true, (311461/1000000)⟩, ⟨148, true, (81563/200000)⟩, ⟨145, true, (319913/1000000)⟩, ⟨235, true, (323729/1000000)⟩, ⟨15, true, (302147/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 58, [24, 31, 65], ⟨589, true, (358423/1000000)⟩⟩, ⟨.polynomial 59, [35, 69, 67], ⟨169, true, (73217/250000)⟩⟩, ⟨.polynomial 60, [20, 70, 66], ⟨189, true, (75441/200000)⟩⟩, ⟨.polynomial 5, [13, 47, 99, 88, 59], ⟨29, true, (117073/1000000)⟩⟩, ⟨.polynomial 6, [101, 82, 43, 10, 66], ⟨123, true, (88889/500000)⟩⟩, ⟨.polynomial 7, [0, 50, 93, 83, 62], ⟨138, true, (27607/250000)⟩⟩, ⟨.polynomial 61, [88, 0, 85, 84, 44], ⟨358, true, (56227/500000)⟩⟩, ⟨.polynomial 8, [100, 92, 15, 93, 70], ⟨469, true, (147077/1000000)⟩⟩]
def state11 : List Endpoint := [⟨469, true, (147077/1000000)⟩, ⟨358, true, (56227/500000)⟩, ⟨138, true, (27607/250000)⟩, ⟨123, true, (88889/500000)⟩, ⟨29, true, (117073/1000000)⟩, ⟨189, true, (75441/200000)⟩, ⟨169, true, (73217/250000)⟩, ⟨589, true, (358423/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 11, [85, 79, 1, 41, 61], ⟨568, true, (117529/1000000)⟩⟩, ⟨.polynomial 62, [14, 9, 84, 81, 58], ⟨457, true, (27431/200000)⟩⟩, ⟨.polynomial 63, [49, 15, 17, 91, 63], ⟨14, true, (270073/1000000)⟩⟩, ⟨.polynomial 64, [50, 44, 18, 24, 64], ⟨16, true, (47063/250000)⟩⟩, ⟨.polynomial 65, [51, 83, 19, 6, 65], ⟨18, true, (260581/1000000)⟩⟩, ⟨.polynomial 66, [86, 84, 17, 85, 64], ⟨178, true, (198283/1000000)⟩⟩, ⟨.polynomial 16, [47, 79, 5, 12, 30], ⟨569, true, (173073/1000000)⟩⟩, ⟨.polynomial 67, [9, 80, 44, 12, 31], ⟨389, true, (120547/1000000)⟩⟩]
def state12 : List Endpoint := [⟨389, true, (120547/1000000)⟩, ⟨569, true, (173073/1000000)⟩, ⟨178, true, (198283/1000000)⟩, ⟨18, true, (260581/1000000)⟩, ⟨16, true, (47063/250000)⟩, ⟨14, true, (270073/1000000)⟩, ⟨457, true, (27431/200000)⟩, ⟨568, true, (117529/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨389, true, (120547/1000000)⟩, ⟨569, true, (173073/1000000)⟩, ⟨178, true, (198283/1000000)⟩, ⟨18, true, (260581/1000000)⟩, ⟨16, true, (47063/250000)⟩, ⟨14, true, (270073/1000000)⟩, ⟨457, true, (27431/200000)⟩, ⟨469, true, (147077/1000000)⟩, ⟨358, true, (56227/500000)⟩, ⟨138, true, (27607/250000)⟩, ⟨123, true, (88889/500000)⟩, ⟨29, true, (117073/1000000)⟩, ⟨169, true, (73217/250000)⟩, ⟨589, true, (358423/1000000)⟩, ⟨489, true, (90427/250000)⟩, ⟨478, true, (316961/1000000)⟩, ⟨149, true, (311461/1000000)⟩, ⟨148, true, (81563/200000)⟩, ⟨145, true, (319913/1000000)⟩, ⟨235, true, (323729/1000000)⟩, ⟨15, true, (302147/1000000)⟩, ⟨34, true, (51329/125000)⟩, ⟨24, true, (66727/200000)⟩, ⟨136, true, (5801/25000)⟩, ⟨36, true, (28079/125000)⟩, ⟨357, false, (534371/1000000)⟩, ⟨347, false, (251729/500000)⟩, ⟨37, true, (13261/40000)⟩, ⟨468, true, (30887/250000)⟩, ⟨17, true, (116147/1000000)⟩, ⟨368, true, (2941/31250)⟩, ⟨567, true, (24471/200000)⟩, ⟨167, true, (26717/250000)⟩, ⟨269, false, (622037/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (700523/1000000)⟩, ⟨13, true, (279/1000)⟩, ⟨269, true, (342691/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (82930772191/100000000000)⟩, ⟨149, false, (258389/500000)⟩, ⟨359, false, (747281/1000000)⟩, ⟨135, false, (174219/200000)⟩, ⟨259, false, (747281/1000000)⟩, ⟨249, false, (438093/500000)⟩, ⟨124, false, (87187853397/100000000000)⟩, ⟨235, false, (747281/1000000)⟩, ⟨59, false, (654288605079/1000000000000)⟩, ⟨58, false, (437778704379/500000000000)⟩, ⟨49, false, (415568444633/500000000000)⟩, ⟨48, false, (36073/50000)⟩, ⟨35, false, (174219/200000)⟩, ⟨24, false, (84902106803/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (25781/200000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (241611/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 14, 15, 17, 18, 19, 20, 21, 22, 23, 25, 26, 29, 31, 36, 37, 38, 39, 43, 45, 48, 50, 52, 53, 54, 55, 57, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 112, 113] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 20, [11, 16, 76, 71, 49], ⟨129, true, (121527/1000000)⟩⟩, ⟨.polynomial 21, [72, 56, 70, 8, 34], ⟨479, true, (31437/250000)⟩⟩, ⟨.polynomial 68, [70, 6, 20, 26, 68, 80, 37], ⟨56, true, (229359/1000000)⟩⟩, ⟨.polynomial 69, [23, 70, 63, 24, 6, 71, 38], ⟨58, true, (49487/100000)⟩⟩, ⟨.polynomial 23, [9, 69, 8, 72, 82, 70, 55], ⟨146, true, (4087/31250)⟩⟩, ⟨.polynomial 70, [37, 13, 61, 71, 7, 70, 30], ⟨168, true, (177779/1000000)⟩⟩, ⟨.polynomial 71, [28, 29, 78, 42, 84, 16, 41], ⟨26, true, (171153/1000000)⟩⟩, ⟨.polynomial 72, [25, 37, 24, 72, 70, 30, 46], ⟨346, true, (108059/1000000)⟩⟩]
def state13 : List Endpoint := [⟨346, true, (108059/1000000)⟩, ⟨26, true, (171153/1000000)⟩, ⟨168, true, (177779/1000000)⟩, ⟨146, true, (4087/31250)⟩, ⟨58, true, (49487/100000)⟩, ⟨56, true, (229359/1000000)⟩, ⟨479, true, (31437/250000)⟩, ⟨129, true, (121527/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 25, [63, 81, 77, 3, 45, 70, 48], ⟨267, true, (21521/125000)⟩⟩, ⟨.polynomial 73, [74, 26, 39, 27, 17, 4, 44], ⟨568, true, (59057/500000)⟩⟩, ⟨.polynomial 26, [30, 38, 70, 88, 13, 74, 58], ⟨146, true, (144029/1000000)⟩⟩, ⟨.polynomial 27, [31, 26, 14, 17, 7, 73, 50], ⟨47, true, (26759/125000)⟩⟩, ⟨.polynomial 28, [34, 70, 83, 89, 23, 18, 61], ⟨257, true, (67153/500000)⟩⟩, ⟨.polynomial 30, [79, 69, 22, 44, 21, 45, 52], ⟨367, true, (10861/100000)⟩⟩, ⟨.polynomial 74, [35, 70, 2, 44, 41, 42, 40], ⟨68, true, (7889/40000)⟩⟩, ⟨.polynomial 75, [81, 69, 24, 16, 23, 27, 54], ⟨369, true, (28117/200000)⟩⟩]
def state14 : List Endpoint := [⟨369, true, (28117/200000)⟩, ⟨68, true, (7889/40000)⟩, ⟨367, true, (10861/100000)⟩, ⟨257, true, (67153/500000)⟩, ⟨47, true, (26759/125000)⟩, ⟨146, true, (144029/1000000)⟩, ⟨568, true, (59057/500000)⟩, ⟨267, true, (21521/125000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 76, [34, 69, 77, 30, 78, 29, 54], ⟨457, true, (140179/1000000)⟩⟩, ⟨.polynomial 34, [10, 95, 89], ⟨24, true, (357153/1000000)⟩⟩, ⟨.polynomial 35, [42, 96, 10], ⟨34, true, (425691/1000000)⟩⟩, ⟨.polynomial 77, [43, 16, 84], ⟨35, true, (546991/1000000)⟩⟩, ⟨.polynomial 36, [98, 5, 48], ⟨48, true, (413773/1000000)⟩⟩, ⟨.polynomial 37, [9, 96, 19], ⟨49, true, (21641/50000)⟩⟩, ⟨.polynomial 38, [13, 91, 77], ⟨269, true, (44771/125000)⟩⟩, ⟨.polynomial 78, [15, 46, 12], ⟨134, true, (15129/31250)⟩⟩]
def state15 : List Endpoint := [⟨134, true, (15129/31250)⟩, ⟨269, true, (44771/125000)⟩, ⟨49, true, (21641/50000)⟩, ⟨48, true, (413773/1000000)⟩, ⟨35, true, (546991/1000000)⟩, ⟨34, true, (425691/1000000)⟩, ⟨24, true, (357153/1000000)⟩, ⟨457, true, (140179/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 40, [7, 86, 85], ⟨145, true, (326179/1000000)⟩⟩, ⟨.polynomial 41, [14, 53, 19], ⟨148, true, (111339/250000)⟩⟩, ⟨.polynomial 42, [65, 16, 20], ⟨156, false, (106683/200000)⟩⟩, ⟨.polynomial 43, [58, 17, 83], ⟨578, true, (333469/1000000)⟩⟩, ⟨.polynomial 44, [18, 29, 82], ⟨589, true, (384187/1000000)⟩⟩, ⟨.polynomial 45, [49], ⟨13, true, (302147/1000000)⟩⟩, ⟨.polynomial 46, [5], ⟨134, false, (673821/1000000)⟩⟩, ⟨.polynomial 46, [7], ⟨145, false, (16121/31250)⟩⟩]
def state16 : List Endpoint := [⟨145, false, (16121/31250)⟩, ⟨134, false, (673821/1000000)⟩, ⟨13, true, (302147/1000000)⟩, ⟨589, true, (384187/1000000)⟩, ⟨578, true, (333469/1000000)⟩, ⟨156, false, (106683/200000)⟩, ⟨148, true, (111339/250000)⟩, ⟨145, true, (326179/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [84, 104, 110, 25, 43, 76], ⟨269, false, (310109/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [85, 105, 111, 26, 11, 104], ⟨469, true, (77143/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [85, 99, 31, 58, 13, 101, 97], ⟨468, true, (63623/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 5,1, false⟩, [85, 0, 20, 113, 55, 10, 95], ⟨156, true, (89807/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 5,7, false⟩, [86, 1, 21, 114, 113, 19, 8], ⟨567, true, (27379/200000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 1,7, true⟩, [87, 2, 22, 115, 66, 99, 39], ⟨167, true, (55327/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [86, 28, 23, 35, 119, 57, 112], ⟨236, true, (144973/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [86, 97, 114, 116, 117, 103, 5], ⟨467, true, (101711/1000000)⟩⟩]
def state17 : List Endpoint := [⟨467, true, (101711/1000000)⟩, ⟨236, true, (144973/1000000)⟩, ⟨167, true, (55327/500000)⟩, ⟨567, true, (27379/200000)⟩, ⟨156, true, (89807/250000)⟩, ⟨468, true, (63623/500000)⟩, ⟨469, true, (77143/500000)⟩, ⟨269, false, (310109/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨467, true, (101711/1000000)⟩, ⟨236, true, (144973/1000000)⟩, ⟨167, true, (55327/500000)⟩, ⟨567, true, (27379/200000)⟩, ⟨156, true, (89807/250000)⟩, ⟨469, true, (77143/500000)⟩, ⟨269, false, (310109/500000)⟩, ⟨145, false, (16121/31250)⟩, ⟨134, false, (673821/1000000)⟩, ⟨13, true, (302147/1000000)⟩, ⟨589, true, (384187/1000000)⟩, ⟨578, true, (333469/1000000)⟩, ⟨156, false, (106683/200000)⟩, ⟨148, true, (111339/250000)⟩, ⟨145, true, (326179/1000000)⟩, ⟨134, true, (15129/31250)⟩, ⟨269, true, (44771/125000)⟩, ⟨35, true, (546991/1000000)⟩, ⟨34, true, (425691/1000000)⟩, ⟨24, true, (357153/1000000)⟩, ⟨457, true, (140179/1000000)⟩, ⟨369, true, (28117/200000)⟩, ⟨367, true, (10861/100000)⟩, ⟨257, true, (67153/500000)⟩, ⟨47, true, (26759/125000)⟩, ⟨146, true, (144029/1000000)⟩, ⟨267, true, (21521/125000)⟩, ⟨346, true, (108059/1000000)⟩, ⟨168, true, (177779/1000000)⟩, ⟨129, true, (121527/1000000)⟩, ⟨389, true, (120547/1000000)⟩, ⟨358, true, (56227/500000)⟩, ⟨138, true, (27607/250000)⟩, ⟨123, true, (88889/500000)⟩, ⟨478, true, (316961/1000000)⟩, ⟨235, true, (323729/1000000)⟩, ⟨15, true, (302147/1000000)⟩, ⟨136, true, (5801/25000)⟩, ⟨357, false, (534371/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (82930772191/100000000000)⟩, ⟨149, false, (258389/500000)⟩, ⟨359, false, (747281/1000000)⟩, ⟨135, false, (174219/200000)⟩, ⟨259, false, (747281/1000000)⟩, ⟨249, false, (438093/500000)⟩, ⟨124, false, (87187853397/100000000000)⟩, ⟨235, false, (747281/1000000)⟩, ⟨59, false, (654288605079/1000000000000)⟩, ⟨58, false, (437778704379/500000000000)⟩, ⟨49, false, (415568444633/500000000000)⟩, ⟨48, false, (36073/50000)⟩, ⟨35, false, (174219/200000)⟩, ⟨24, false, (84902106803/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (25781/200000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (241611/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 22, 23, 24, 26, 27, 28, 29, 31, 32, 34, 39, 40, 48, 49, 50, 55, 59, 60, 63, 65, 74, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [45, 5, 16, 73, 75, 68, 30], ⟨368, true, (95923/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 0,1, true⟩, [45, 60, 71, 24, 82, 37, 78], ⟨17, true, (29757/250000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,9, false⟩, [8, 58, 72, 28, 74, 7], ⟨479, true, (63599/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [11, 28, 40, 30, 85, 22, 84], ⟨26, true, (45991/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,8, true⟩, [47, 8, 41, 70, 35, 65], ⟨568, true, (120467/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [43, 8, 27, 71, 73, 69, 39], ⟨468, true, (131977/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [13, 68, 69, 26, 24, 23, 15], ⟨37, true, (184279/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [14, 69, 70, 27, 46, 15], ⟨347, false, (486037/1000000)⟩⟩]
def state18 : List Endpoint := [⟨347, false, (486037/1000000)⟩, ⟨37, true, (184279/500000)⟩, ⟨468, true, (131977/1000000)⟩, ⟨568, true, (120467/1000000)⟩, ⟨26, true, (45991/250000)⟩, ⟨479, true, (63599/500000)⟩, ⟨17, true, (29757/250000)⟩, ⟨368, true, (95923/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,5, true⟩, [15, 70, 71, 28, 77, 51], ⟨357, false, (26689/50000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, true⟩, [16, 71, 72, 29, 24, 76], ⟨137, true, (212389/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 5,8, false⟩, [17, 72, 73, 30, 74, 50], ⟨578, false, (128383/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 1,8, false⟩, [18, 73, 74, 31, 24, 72], ⟨178, true, (205399/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,3, false⟩, [24, 14, 15, 74, 47, 45, 13], ⟨237, true, (190473/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 5,9, false⟩, [53, 41, 8, 17, 73, 23], ⟨569, true, (89963/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 1,8, true⟩, [54, 42, 9, 18, 54], ⟨168, false, (349613/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 4,5, false⟩, [55, 3, 26, 77, 29, 79], ⟨457, true, (141587/1000000)⟩⟩]
def state19 : List Endpoint := [⟨457, true, (141587/1000000)⟩, ⟨168, false, (349613/1000000)⟩, ⟨569, true, (89963/500000)⟩, ⟨237, true, (190473/1000000)⟩, ⟨178, true, (205399/1000000)⟩, ⟨578, false, (128383/250000)⟩, ⟨137, true, (212389/1000000)⟩, ⟨357, false, (26689/50000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 1,8, true⟩, [56, 4, 27, 78, 56], ⟨178, false, (402839/1000000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 0,3, false⟩, [6, 74, 12, 20, 34, 10, 97], ⟨36, true, (239859/1000000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 2,3, false⟩, [7, 75, 13, 21, 53, 5, 93], ⟨236, true, (3153/20000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 3,1, true⟩, [8, 76, 14, 22, 86, 9, 51], ⟨136, true, (24003/100000)⟩⟩, ⟨.polynomial 48, [16, 99, 93], ⟨24, true, (92491/250000)⟩⟩, ⟨.polynomial 49, [3, 100, 48], ⟨34, true, (220459/500000)⟩⟩, ⟨.polynomial 50, [46, 98, 19], ⟨49, true, (43427/100000)⟩⟩, ⟨.polynomial 51, [101, 21, 85], ⟨15, true, (76257/250000)⟩⟩]
def state20 : List Endpoint := [⟨15, true, (76257/250000)⟩, ⟨49, true, (43427/100000)⟩, ⟨34, true, (220459/500000)⟩, ⟨24, true, (92491/250000)⟩, ⟨136, true, (24003/100000)⟩, ⟨236, true, (3153/20000)⟩, ⟨36, true, (239859/1000000)⟩, ⟨178, false, (402839/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 52, [5, 95, 90], ⟨235, true, (6873/20000)⟩⟩, ⟨.polynomial 79, [91, 47, 28], ⟨357, true, (67701/200000)⟩⟩, ⟨.polynomial 80, [92, 47, 12], ⟨359, true, (413511/1000000)⟩⟩, ⟨.polynomial 53, [11, 90, 89], ⟨145, true, (327587/1000000)⟩⟩, ⟨.polynomial 54, [53, 22, 56], ⟨148, true, (90757/200000)⟩⟩, ⟨.polynomial 1, [92, 26, 87], ⟨149, true, (156599/500000)⟩⟩, ⟨.polynomial 55, [30, 24, 87], ⟨478, true, (10209/31250)⟩⟩, ⟨.polynomial 57, [34, 26, 88], ⟨578, true, (175181/500000)⟩⟩]
def state21 : List Endpoint := [⟨578, true, (175181/500000)⟩, ⟨478, true, (10209/31250)⟩, ⟨149, true, (156599/500000)⟩, ⟨148, true, (90757/200000)⟩, ⟨145, true, (327587/1000000)⟩, ⟨359, true, (413511/1000000)⟩, ⟨357, true, (67701/200000)⟩, ⟨235, true, (6873/20000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨578, true, (175181/500000)⟩, ⟨478, true, (10209/31250)⟩, ⟨149, true, (156599/500000)⟩, ⟨148, true, (90757/200000)⟩, ⟨145, true, (327587/1000000)⟩, ⟨359, true, (413511/1000000)⟩, ⟨357, true, (67701/200000)⟩, ⟨235, true, (6873/20000)⟩, ⟨15, true, (76257/250000)⟩, ⟨49, true, (43427/100000)⟩, ⟨34, true, (220459/500000)⟩, ⟨24, true, (92491/250000)⟩, ⟨136, true, (24003/100000)⟩, ⟨36, true, (239859/1000000)⟩, ⟨178, false, (402839/1000000)⟩, ⟨168, false, (349613/1000000)⟩, ⟨178, true, (205399/1000000)⟩, ⟨357, false, (26689/50000)⟩, ⟨347, false, (486037/1000000)⟩, ⟨37, true, (184279/500000)⟩, ⟨468, true, (131977/1000000)⟩, ⟨17, true, (29757/250000)⟩, ⟨368, true, (95923/1000000)⟩, ⟨467, true, (101711/1000000)⟩, ⟨167, true, (55327/500000)⟩, ⟨156, true, (89807/250000)⟩, ⟨269, false, (310109/500000)⟩, ⟨145, false, (16121/31250)⟩, ⟨134, false, (673821/1000000)⟩, ⟨13, true, (302147/1000000)⟩, ⟨269, true, (44771/125000)⟩, ⟨367, true, (10861/100000)⟩, ⟨146, true, (144029/1000000)⟩, ⟨129, true, (121527/1000000)⟩, ⟨358, true, (56227/500000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (82930772191/100000000000)⟩, ⟨149, false, (258389/500000)⟩, ⟨359, false, (747281/1000000)⟩, ⟨135, false, (174219/200000)⟩, ⟨259, false, (747281/1000000)⟩, ⟨249, false, (438093/500000)⟩, ⟨124, false, (87187853397/100000000000)⟩, ⟨235, false, (747281/1000000)⟩, ⟨59, false, (654288605079/1000000000000)⟩, ⟨58, false, (437778704379/500000000000)⟩, ⟨49, false, (415568444633/500000000000)⟩, ⟨48, false, (36073/50000)⟩, ⟨35, false, (174219/200000)⟩, ⟨24, false, (84902106803/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (25781/200000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (241611/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 17, 20, 23, 24, 25, 26, 30, 31, 32, 34, 36, 38, 39, 40, 41, 48, 54, 57, 61, 63, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 59, [24, 54, 52], ⟨169, true, (148327/500000)⟩⟩, ⟨.polynomial 60, [17, 55, 51], ⟨189, true, (391399/1000000)⟩⟩, ⟨.polynomial 5, [13, 35, 79, 70, 44], ⟨29, true, (125593/1000000)⟩⟩, ⟨.polynomial 6, [81, 66, 32, 10, 51], ⟨123, true, (19329/100000)⟩⟩, ⟨.polynomial 7, [0, 38, 75, 67, 47], ⟨138, true, (1804/15625)⟩⟩, ⟨.polynomial 61, [70, 0, 69, 68, 33], ⟨358, true, (7367/62500)⟩⟩, ⟨.polynomial 8, [81, 74, 15, 75, 55], ⟨469, true, (30897/200000)⟩⟩, ⟨.polynomial 64, [36, 32, 15, 19, 46], ⟨16, true, (208651/1000000)⟩⟩]
def state22 : List Endpoint := [⟨16, true, (208651/1000000)⟩, ⟨469, true, (30897/200000)⟩, ⟨358, true, (7367/62500)⟩, ⟨138, true, (1804/15625)⟩, ⟨123, true, (19329/100000)⟩, ⟨29, true, (125593/1000000)⟩, ⟨189, true, (391399/1000000)⟩, ⟨169, true, (148327/500000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 65, [37, 65, 16, 3, 47], ⟨18, true, (70287/250000)⟩⟩, ⟨.polynomial 66, [68, 66, 12, 67, 36], ⟨178, true, (206919/1000000)⟩⟩, ⟨.polynomial 81, [22, 61, 32, 9, 25], ⟨369, true, (72621/500000)⟩⟩, ⟨.polynomial 17, [70, 11, 12, 69, 25], ⟨457, true, (9769/62500)⟩⟩, ⟨.polynomial 67, [7, 63, 34, 10, 27], ⟨389, true, (1381/10000)⟩⟩, ⟨.polynomial 21, [81, 65, 79, 6, 39], ⟨479, true, (31807/250000)⟩⟩, ⟨.polynomial 68, [79, 6, 18, 27, 77, 89, 42], ⟨56, true, (252311/1000000)⟩⟩, ⟨.polynomial 69, [23, 79, 72, 25, 6, 80, 43], ⟨58, true, (275003/500000)⟩⟩]
def state23 : List Endpoint := [⟨58, true, (275003/500000)⟩, ⟨56, true, (252311/1000000)⟩, ⟨479, true, (31807/250000)⟩, ⟨389, true, (1381/10000)⟩, ⟨457, true, (9769/62500)⟩, ⟨369, true, (72621/500000)⟩, ⟨178, true, (206919/1000000)⟩, ⟨18, true, (70287/250000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 24, [67, 79, 14, 78, 15, 10, 54], ⟨168, true, (181871/1000000)⟩⟩, ⟨.polynomial 71, [28, 29, 86, 46, 92, 13, 45], ⟨26, true, (200169/1000000)⟩⟩, ⟨.polynomial 72, [22, 40, 21, 80, 78, 30, 54], ⟨346, true, (7231/62500)⟩⟩, ⟨.polynomial 25, [71, 89, 85, 51, 49, 78, 56], ⟨267, true, (177337/1000000)⟩⟩, ⟨.polynomial 82, [82, 79, 51, 24, 26, 52, 48], ⟨567, true, (137993/1000000)⟩⟩, ⟨.polynomial 73, [83, 24, 43, 25, 15, 53, 49], ⟨568, true, (6723/50000)⟩⟩, ⟨.polynomial 83, [84, 24, 11, 26, 27, 54, 50], ⟨569, true, (101113/500000)⟩⟩, ⟨.polynomial 26, [31, 43, 80, 98, 14, 84, 68], ⟨146, true, (37389/250000)⟩⟩]
def state24 : List Endpoint := [⟨146, true, (37389/250000)⟩, ⟨569, true, (101113/500000)⟩, ⟨568, true, (6723/50000)⟩, ⟨567, true, (137993/1000000)⟩, ⟨267, true, (177337/1000000)⟩, ⟨346, true, (7231/62500)⟩, ⟨26, true, (200169/1000000)⟩, ⟨168, true, (181871/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 27, [32, 25, 15, 12, 8, 83, 60], ⟨47, true, (234827/1000000)⟩⟩, ⟨.polynomial 28, [36, 80, 93, 99, 22, 13, 71], ⟨257, true, (142671/1000000)⟩⟩, ⟨.polynomial 30, [89, 79, 21, 5, 20, 50, 62], ⟨367, true, (22553/200000)⟩⟩, ⟨.polynomial 74, [37, 80, 2, 49, 46, 47, 45], ⟨68, true, (57697/250000)⟩⟩, ⟨.polynomial 84, [32, 81, 86, 48, 87, 6, 43], ⟨457, true, (31603/200000)⟩⟩, ⟨.polynomial 35, [42, 104, 10], ⟨34, true, (89711/200000)⟩⟩, ⟨.polynomial 77, [43, 15, 92], ⟨35, true, (58517/100000)⟩⟩, ⟨.polynomial 37, [6, 103, 17], ⟨49, true, (91011/200000)⟩⟩]
def state25 : List Endpoint := [⟨49, true, (91011/200000)⟩, ⟨35, true, (58517/100000)⟩, ⟨34, true, (89711/200000)⟩, ⟨457, true, (31603/200000)⟩, ⟨68, true, (57697/250000)⟩, ⟨367, true, (22553/200000)⟩, ⟨257, true, (142671/1000000)⟩, ⟨47, true, (234827/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨49, true, (91011/200000)⟩, ⟨35, true, (58517/100000)⟩, ⟨34, true, (89711/200000)⟩, ⟨457, true, (31603/200000)⟩, ⟨68, true, (57697/250000)⟩, ⟨367, true, (22553/200000)⟩, ⟨257, true, (142671/1000000)⟩, ⟨146, true, (37389/250000)⟩, ⟨569, true, (101113/500000)⟩, ⟨568, true, (6723/50000)⟩, ⟨567, true, (137993/1000000)⟩, ⟨267, true, (177337/1000000)⟩, ⟨346, true, (7231/62500)⟩, ⟨26, true, (200169/1000000)⟩, ⟨168, true, (181871/1000000)⟩, ⟨56, true, (252311/1000000)⟩, ⟨479, true, (31807/250000)⟩, ⟨389, true, (1381/10000)⟩, ⟨178, true, (206919/1000000)⟩, ⟨358, true, (7367/62500)⟩, ⟨138, true, (1804/15625)⟩, ⟨123, true, (19329/100000)⟩, ⟨29, true, (125593/1000000)⟩, ⟨478, true, (10209/31250)⟩, ⟨235, true, (6873/20000)⟩, ⟨15, true, (76257/250000)⟩, ⟨136, true, (24003/100000)⟩, ⟨357, false, (26689/50000)⟩, ⟨468, true, (131977/1000000)⟩, ⟨17, true, (29757/250000)⟩, ⟨467, true, (101711/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (82930772191/100000000000)⟩, ⟨149, false, (258389/500000)⟩, ⟨135, false, (174219/200000)⟩, ⟨259, false, (747281/1000000)⟩, ⟨249, false, (438093/500000)⟩, ⟨235, false, (747281/1000000)⟩, ⟨59, false, (654288605079/1000000000000)⟩, ⟨58, false, (437778704379/500000000000)⟩, ⟨48, false, (36073/50000)⟩, ⟨35, false, (174219/200000)⟩, ⟨24, false, (84902106803/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (25781/200000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (241611/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 22, 26, 27, 28, 29, 33, 39, 40, 44, 49, 52, 53, 55, 67, 68, 69, 71, 72, 73, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 85, [15, 4, 9], ⟨58, true, (617559/1000000)⟩⟩, ⟨.polynomial 86, [63, 12, 31], ⟨247, true, (23253/62500)⟩⟩, ⟨.polynomial 38, [13, 61, 47], ⟨269, true, (363337/1000000)⟩⟩, ⟨.polynomial 78, [15, 29, 10], ⟨134, true, (252641/500000)⟩⟩, ⟨.polynomial 40, [7, 56, 55], ⟨145, true, (68803/200000)⟩⟩, ⟨.polynomial 41, [12, 33, 19], ⟨148, true, (115851/250000)⟩⟩, ⟨.polynomial 42, [38, 15, 20], ⟨156, false, (512977/1000000)⟩⟩, ⟨.polynomial 43, [17, 16, 53], ⟨578, true, (365453/1000000)⟩⟩]
def state26 : List Endpoint := [⟨578, true, (365453/1000000)⟩, ⟨156, false, (512977/1000000)⟩, ⟨148, true, (115851/250000)⟩, ⟨145, true, (68803/200000)⟩, ⟨134, true, (252641/500000)⟩, ⟨269, true, (363337/1000000)⟩, ⟨247, true, (23253/62500)⟩, ⟨58, true, (617559/1000000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 44, [17, 16, 52], ⟨589, true, (214843/500000)⟩⟩, ⟨.polynomial 45, [34], ⟨13, true, (76257/250000)⟩⟩, ⟨.polynomial 46, [5], ⟨134, false, (131197/200000)⟩⟩, ⟨.polynomial 46, [7], ⟨145, false, (247359/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [54, 74, 80, 25, 34, 48], ⟨269, false, (619051/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [55, 75, 81, 26, 13, 74], ⟨469, true, (157331/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 5,1, false⟩, [54, 42, 18, 82, 39, 9, 64], ⟨156, true, (9191/25000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 5,7, false⟩, [55, 43, 19, 83, 82, 18, 7], ⟨567, true, (74459/500000)⟩⟩]
def state27 : List Endpoint := [⟨567, true, (74459/500000)⟩, ⟨156, true, (9191/25000)⟩, ⟨469, true, (157331/1000000)⟩, ⟨269, false, (619051/1000000)⟩, ⟨145, false, (247359/500000)⟩, ⟨134, false, (131197/200000)⟩, ⟨13, true, (76257/250000)⟩, ⟨589, true, (214843/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 1,7, true⟩, [56, 44, 20, 84, 45, 68, 34], ⟨167, true, (56223/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [56, 26, 21, 32, 88, 41, 81], ⟨236, true, (39767/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [56, 66, 83, 85, 86, 72, 4], ⟨467, true, (102143/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [55, 5, 16, 81, 83, 76, 36], ⟨368, true, (48893/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [56, 36, 79, 18, 84, 77, 37], ⟨378, true, (2243/20000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 0,1, true⟩, [56, 69, 80, 27, 91, 46, 87], ⟨17, true, (119387/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,9, false⟩, [9, 67, 81, 33, 83, 8], ⟨479, true, (25579/200000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [50, 7, 28, 78, 80, 76, 46], ⟨468, true, (26743/200000)⟩⟩]
def state28 : List Endpoint := [⟨468, true, (26743/200000)⟩, ⟨479, true, (25579/200000)⟩, ⟨17, true, (119387/1000000)⟩, ⟨378, true, (2243/20000)⟩, ⟨368, true, (48893/500000)⟩, ⟨467, true, (102143/1000000)⟩, ⟨236, true, (39767/250000)⟩, ⟨167, true, (56223/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨468, true, (26743/200000)⟩, ⟨479, true, (25579/200000)⟩, ⟨17, true, (119387/1000000)⟩, ⟨378, true, (2243/20000)⟩, ⟨368, true, (48893/500000)⟩, ⟨467, true, (102143/1000000)⟩, ⟨236, true, (39767/250000)⟩, ⟨167, true, (56223/500000)⟩, ⟨567, true, (74459/500000)⟩, ⟨156, true, (9191/25000)⟩, ⟨145, false, (247359/500000)⟩, ⟨134, false, (131197/200000)⟩, ⟨13, true, (76257/250000)⟩, ⟨589, true, (214843/500000)⟩, ⟨578, true, (365453/1000000)⟩, ⟨156, false, (512977/1000000)⟩, ⟨148, true, (115851/250000)⟩, ⟨145, true, (68803/200000)⟩, ⟨134, true, (252641/500000)⟩, ⟨269, true, (363337/1000000)⟩, ⟨58, true, (617559/1000000)⟩, ⟨35, true, (58517/100000)⟩, ⟨34, true, (89711/200000)⟩, ⟨457, true, (31603/200000)⟩, ⟨367, true, (22553/200000)⟩, ⟨146, true, (37389/250000)⟩, ⟨568, true, (6723/50000)⟩, ⟨346, true, (7231/62500)⟩, ⟨168, true, (181871/1000000)⟩, ⟨358, true, (7367/62500)⟩, ⟨138, true, (1804/15625)⟩, ⟨123, true, (19329/100000)⟩, ⟨235, true, (6873/20000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (82930772191/100000000000)⟩, ⟨149, false, (258389/500000)⟩, ⟨135, false, (174219/200000)⟩, ⟨249, false, (438093/500000)⟩, ⟨235, false, (747281/1000000)⟩, ⟨58, false, (437778704379/500000000000)⟩, ⟨35, false, (174219/200000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (25781/200000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (241611/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 25, 26, 27, 29, 31, 33, 36, 38, 43, 44, 45, 48, 55, 56, 57, 58, 60, 61, 63, 65, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 86, 87, 88, 91, 92, 93, 95] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [10, 48, 49, 23, 22, 21, 12], ⟨37, true, (384671/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [11, 49, 50, 24, 34, 12], ⟨347, false, (466877/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,5, true⟩, [12, 50, 51, 25, 56, 38], ⟨357, false, (129839/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, true⟩, [13, 51, 52, 26, 21, 55], ⟨137, true, (28181/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 5,8, false⟩, [14, 52, 53, 27, 54, 38], ⟨578, false, (500029/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 1,8, false⟩, [15, 53, 54, 28, 21, 52], ⟨178, true, (8703/40000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,3, false⟩, [21, 13, 14, 54, 38, 37, 12], ⟨237, true, (209463/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 5,9, false⟩, [41, 35, 33, 16, 53, 20], ⟨569, true, (102781/500000)⟩⟩]
def state29 : List Endpoint := [⟨569, true, (102781/500000)⟩, ⟨237, true, (209463/1000000)⟩, ⟨178, true, (8703/40000)⟩, ⟨578, false, (500029/1000000)⟩, ⟨137, true, (28181/125000)⟩, ⟨357, false, (129839/250000)⟩, ⟨347, false, (466877/1000000)⟩, ⟨37, true, (384671/1000000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(5,1,8), 6, 1,8, true⟩, [42, 36, 34, 17, 42], ⟨168, false, (40901/125000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 4,5, false⟩, [43, 3, 23, 57, 26, 59], ⟨457, true, (162027/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 1,8, true⟩, [44, 4, 24, 58, 44], ⟨178, false, (74171/200000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 0,3, false⟩, [6, 55, 37, 19, 32, 10, 73], ⟨36, true, (262969/1000000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 2,3, false⟩, [7, 56, 38, 20, 44, 5, 71], ⟨236, true, (34187/200000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 3,1, true⟩, [8, 57, 39, 21, 65, 9, 43], ⟨136, true, (63159/250000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 1,8, false⟩, [9, 58, 40, 22, 61, 8], ⟨168, true, (187583/1000000)⟩⟩, ⟨.polynomial 49, [3, 76, 42], ⟨34, true, (94333/200000)⟩⟩]
def state30 : List Endpoint := [⟨34, true, (94333/200000)⟩, ⟨168, true, (187583/1000000)⟩, ⟨136, true, (63159/250000)⟩, ⟨236, true, (34187/200000)⟩, ⟨36, true, (262969/1000000)⟩, ⟨178, false, (74171/200000)⟩, ⟨457, true, (162027/1000000)⟩, ⟨168, false, (40901/125000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 51, [76, 18, 64], ⟨15, true, (305387/1000000)⟩⟩, ⟨.polynomial 52, [4, 73, 68], ⟨235, true, (71387/200000)⟩⟩, ⟨.polynomial 87, [45, 4, 43], ⟨134, true, (8092/15625)⟩⟩, ⟨.polynomial 88, [70, 5, 28], ⟨135, true, (178319/250000)⟩⟩, ⟨.polynomial 79, [71, 44, 28], ⟨357, true, (354683/1000000)⟩⟩, ⟨.polynomial 53, [11, 70, 69], ⟨145, true, (348027/1000000)⟩⟩, ⟨.polynomial 54, [47, 22, 7], ⟨148, true, (235427/500000)⟩⟩, ⟨.polynomial 1, [72, 24, 68], ⟨149, true, (62779/200000)⟩⟩]
def state31 : List Endpoint := [⟨149, true, (62779/200000)⟩, ⟨148, true, (235427/500000)⟩, ⟨145, true, (348027/1000000)⟩, ⟨357, true, (354683/1000000)⟩, ⟨135, true, (178319/250000)⟩, ⟨134, true, (8092/15625)⟩, ⟨235, true, (71387/200000)⟩, ⟨15, true, (305387/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 55, [29, 24, 68], ⟨478, true, (164429/500000)⟩⟩, ⟨.polynomial 57, [33, 51, 69], ⟨578, true, (188189/500000)⟩⟩, ⟨.polynomial 58, [52, 18, 68], ⟨589, true, (216511/500000)⟩⟩, ⟨.polynomial 59, [34, 72, 70], ⟨169, true, (149223/500000)⟩⟩, ⟨.polynomial 60, [22, 73, 69], ⟨189, true, (16143/40000)⟩⟩, ⟨.polynomial 6, [92, 9, 41, 11, 69], ⟨123, true, (201137/1000000)⟩⟩, ⟨.polynomial 7, [0, 59, 89, 10, 68], ⟨138, true, (60247/500000)⟩⟩, ⟨.polynomial 61, [85, 0, 84, 11, 42], ⟨358, true, (78/625)⟩⟩]
def state32 : List Endpoint := [⟨358, true, (78/625)⟩, ⟨138, true, (60247/500000)⟩, ⟨123, true, (201137/1000000)⟩, ⟨189, true, (16143/40000)⟩, ⟨169, true, (149223/500000)⟩, ⟨589, true, (216511/500000)⟩, ⟨578, true, (188189/500000)⟩, ⟨478, true, (164429/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨358, true, (78/625)⟩, ⟨138, true, (60247/500000)⟩, ⟨189, true, (16143/40000)⟩, ⟨169, true, (149223/500000)⟩, ⟨589, true, (216511/500000)⟩, ⟨578, true, (188189/500000)⟩, ⟨478, true, (164429/500000)⟩, ⟨149, true, (62779/200000)⟩, ⟨148, true, (235427/500000)⟩, ⟨145, true, (348027/1000000)⟩, ⟨357, true, (354683/1000000)⟩, ⟨135, true, (178319/250000)⟩, ⟨134, true, (8092/15625)⟩, ⟨15, true, (305387/1000000)⟩, ⟨34, true, (94333/200000)⟩, ⟨136, true, (63159/250000)⟩, ⟨36, true, (262969/1000000)⟩, ⟨178, false, (74171/200000)⟩, ⟨168, false, (40901/125000)⟩, ⟨578, false, (500029/1000000)⟩, ⟨357, false, (129839/250000)⟩, ⟨347, false, (466877/1000000)⟩, ⟨37, true, (384671/1000000)⟩, ⟨468, true, (26743/200000)⟩, ⟨17, true, (119387/1000000)⟩, ⟨378, true, (2243/20000)⟩, ⟨368, true, (48893/500000)⟩, ⟨167, true, (56223/500000)⟩, ⟨156, true, (9191/25000)⟩, ⟨145, false, (247359/500000)⟩, ⟨134, false, (131197/200000)⟩, ⟨13, true, (76257/250000)⟩, ⟨269, true, (363337/1000000)⟩, ⟨58, true, (617559/1000000)⟩, ⟨367, true, (22553/200000)⟩, ⟨146, true, (37389/250000)⟩, ⟨568, true, (6723/50000)⟩, ⟨158, false, (82930772191/100000000000)⟩, ⟨149, false, (258389/500000)⟩, ⟨135, false, (174219/200000)⟩, ⟨249, false, (438093/500000)⟩, ⟨235, false, (747281/1000000)⟩, ⟨58, false, (437778704379/500000000000)⟩, ⟨35, false, (174219/200000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (241611/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 18, 20, 21, 23, 27, 29, 30, 31, 32, 34, 35, 36, 39, 41, 42, 43, 44, 51, 52, 56, 57, 58, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 79, 80, 81, 82, 83, 85, 87, 89, 90, 91, 92, 93, 94, 95] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 89, [11, 50, 0, 9, 37], ⟨345, true, (132361/1000000)⟩⟩, ⟨.polynomial 90, [10, 37, 51, 29, 38], ⟨456, true, (19531/200000)⟩⟩, ⟨.polynomial 63, [33, 11, 15, 14, 41], ⟨14, true, (303427/1000000)⟩⟩, ⟨.polynomial 64, [34, 31, 16, 18, 42], ⟨16, true, (217303/1000000)⟩⟩, ⟨.polynomial 65, [35, 51, 17, 5, 43], ⟨18, true, (285257/1000000)⟩⟩, ⟨.polynomial 15, [17, 53, 16, 54, 34], ⟨137, true, (231441/1000000)⟩⟩, ⟨.polynomial 66, [55, 53, 14, 54, 35], ⟨178, true, (6843/31250)⟩⟩, ⟨.polynomial 17, [56, 12, 13, 55, 24], ⟨457, true, (176853/1000000)⟩⟩]
def state33 : List Endpoint := [⟨457, true, (176853/1000000)⟩, ⟨178, true, (6843/31250)⟩, ⟨137, true, (231441/1000000)⟩, ⟨18, true, (285257/1000000)⟩, ⟨16, true, (217303/1000000)⟩, ⟨14, true, (303427/1000000)⟩, ⟨456, true, (19531/200000)⟩, ⟨345, true, (132361/1000000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 67, [9, 52, 34, 10, 26], ⟨389, true, (30971/200000)⟩⟩, ⟨.polynomial 68, [8, 5, 18, 25, 20, 67, 39], ⟨56, true, (71121/250000)⟩⟩, ⟨.polynomial 91, [40, 52, 9, 5, 19, 69, 21], ⟨48, false, (706921/1000000)⟩⟩, ⟨.polynomial 70, [38, 11, 57, 22, 4, 62, 31], ⟨168, true, (48489/250000)⟩⟩, ⟨.polynomial 72, [21, 38, 20, 63, 62, 27, 49], ⟨346, true, (12217/100000)⟩⟩, ⟨.polynomial 25, [58, 68, 66, 48, 45, 62, 51], ⟨267, true, (89631/500000)⟩⟩, ⟨.polynomial 82, [65, 63, 48, 23, 24, 49, 44], ⟨567, true, (76937/500000)⟩⟩, ⟨.polynomial 73, [66, 23, 41, 24, 15, 50, 45], ⟨568, true, (29417/200000)⟩⟩]
def state34 : List Endpoint := [⟨568, true, (29417/200000)⟩, ⟨567, true, (76937/500000)⟩, ⟨267, true, (89631/500000)⟩, ⟨346, true, (12217/100000)⟩, ⟨168, true, (48489/250000)⟩, ⟨48, false, (706921/1000000)⟩, ⟨56, true, (71121/250000)⟩, ⟨389, true, (30971/200000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 92, [27, 74, 29, 3, 47, 14, 59], ⟨146, true, (19147/125000)⟩⟩, ⟨.polynomial 27, [30, 23, 12, 9, 50, 66, 54], ⟨47, true, (125593/500000)⟩⟩, ⟨.polynomial 93, [48, 60, 15, 18, 49, 68, 65], ⟨34, false, (366079/500000)⟩⟩, ⟨.polynomial 94, [2, 23, 22, 69, 26, 3, 56], ⟨469, true, (1057/6250)⟩⟩, ⟨.polynomial 30, [31, 66, 21, 5, 20, 47, 57], ⟨367, true, (59633/500000)⟩⟩, ⟨.polynomial 74, [35, 67, 3, 47, 43, 44, 42], ⟨68, true, (128367/500000)⟩⟩, ⟨.polynomial 84, [31, 68, 70, 45, 71, 6, 40], ⟨457, true, (178727/1000000)⟩⟩, ⟨.polynomial 95, [34, 69, 51, 48, 74, 16, 42], ⟨136, true, (51169/200000)⟩⟩]
def state35 : List Endpoint := [⟨136, true, (51169/200000)⟩, ⟨457, true, (178727/1000000)⟩, ⟨68, true, (128367/500000)⟩, ⟨367, true, (59633/500000)⟩, ⟨469, true, (1057/6250)⟩, ⟨34, false, (366079/500000)⟩, ⟨47, true, (125593/500000)⟩, ⟨146, true, (19147/125000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨136, true, (51169/200000)⟩, ⟨457, true, (178727/1000000)⟩, ⟨68, true, (128367/500000)⟩, ⟨367, true, (59633/500000)⟩, ⟨469, true, (1057/6250)⟩, ⟨34, false, (366079/500000)⟩, ⟨146, true, (19147/125000)⟩, ⟨568, true, (29417/200000)⟩, ⟨567, true, (76937/500000)⟩, ⟨267, true, (89631/500000)⟩, ⟨346, true, (12217/100000)⟩, ⟨168, true, (48489/250000)⟩, ⟨48, false, (706921/1000000)⟩, ⟨56, true, (71121/250000)⟩, ⟨389, true, (30971/200000)⟩, ⟨137, true, (231441/1000000)⟩, ⟨14, true, (303427/1000000)⟩, ⟨345, true, (132361/1000000)⟩, ⟨358, true, (78/625)⟩, ⟨138, true, (60247/500000)⟩, ⟨478, true, (164429/500000)⟩, ⟨15, true, (305387/1000000)⟩, ⟨36, true, (262969/1000000)⟩, ⟨357, false, (129839/250000)⟩, ⟨468, true, (26743/200000)⟩, ⟨17, true, (119387/1000000)⟩, ⟨156, true, (9191/25000)⟩, ⟨158, false, (82930772191/100000000000)⟩, ⟨249, false, (438093/500000)⟩, ⟨235, false, (747281/1000000)⟩, ⟨58, false, (437778704379/500000000000)⟩, ⟨35, false, (174219/200000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 21, 23, 24, 25, 30, 37, 40, 44, 47, 48, 52, 61, 64, 65, 66, 67, 69, 70, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 35, [22, 43, 10], ⟨34, true, (478139/1000000)⟩⟩, ⟨.polynomial 77, [23, 14, 38], ⟨35, true, (640453/1000000)⟩⟩, ⟨.polynomial 36, [45, 4, 26], ⟨48, true, (483449/1000000)⟩⟩, ⟨.polynomial 38, [12, 42, 35], ⟨269, true, (182631/500000)⟩⟩, ⟨.polynomial 78, [14, 4, 10], ⟨134, true, (531191/1000000)⟩⟩, ⟨.polynomial 96, [42, 5, 31], ⟨135, true, (143297/200000)⟩⟩, ⟨.polynomial 40, [7, 41, 40], ⟨145, true, (364727/1000000)⟩⟩, ⟨.polynomial 41, [13, 31, 18], ⟨148, true, (480847/1000000)⟩⟩]
def state36 : List Endpoint := [⟨148, true, (480847/1000000)⟩, ⟨145, true, (364727/1000000)⟩, ⟨135, true, (143297/200000)⟩, ⟨134, true, (531191/1000000)⟩, ⟨269, true, (182631/500000)⟩, ⟨48, true, (483449/1000000)⟩, ⟨35, true, (640453/1000000)⟩, ⟨34, true, (478139/1000000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 42, [34, 15, 19], ⟨158, true, (708681/1000000)⟩⟩, ⟨.polynomial 43, [17, 16, 42], ⟨578, true, (393959/1000000)⟩⟩, ⟨.polynomial 45, [31], ⟨13, true, (305387/1000000)⟩⟩, ⟨.polynomial 46, [4], ⟨134, false, (635273/1000000)⟩⟩, ⟨.polynomial 46, [7], ⟨145, false, (468809/1000000)⟩⟩, ⟨.polynomial 47, [30], ⟨135, false, (867639/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [19, 24, 57, 36, 39, 29, 49], ⟨167, true, (28747/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [46, 52, 28, 37, 12, 53, 51], ⟨468, true, (26937/200000)⟩⟩]
def state37 : List Endpoint := [⟨468, true, (26937/200000)⟩, ⟨167, true, (28747/250000)⟩, ⟨135, false, (867639/1000000)⟩, ⟨145, false, (468809/1000000)⟩, ⟨134, false, (635273/1000000)⟩, ⟨13, true, (305387/1000000)⟩, ⟨578, true, (393959/1000000)⟩, ⟨158, true, (708681/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 5,1, false⟩, [28, 0, 18, 59, 37, 9, 7], ⟨156, true, (379993/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 5,7, false⟩, [29, 1, 19, 60, 59, 18, 7], ⟨567, true, (81863/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [46, 22, 14, 58, 59, 56, 32], ⟨368, true, (19913/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,1, false⟩, [7, 25, 19, 29, 7], ⟨136, false, (359927/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [43, 2, 23, 57, 58, 56, 40], ⟨468, true, (67617/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [8, 55, 56, 22, 20, 19, 10], ⟨37, true, (3249/8000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [9, 56, 57, 23, 38, 43], ⟨17, true, (120773/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, true⟩, [10, 57, 58, 24, 18, 17], ⟨137, true, (247507/1000000)⟩⟩]
def state38 : List Endpoint := [⟨137, true, (247507/1000000)⟩, ⟨17, true, (120773/1000000)⟩, ⟨37, true, (3249/8000)⟩, ⟨468, true, (67617/500000)⟩, ⟨136, false, (359927/1000000)⟩, ⟨368, true, (19913/200000)⟩, ⟨567, true, (81863/500000)⟩, ⟨156, true, (379993/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 5,8, false⟩, [11, 58, 59, 25, 60, 51], ⟨578, false, (481831/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 1,8, false⟩, [12, 59, 60, 26, 17, 16], ⟨178, true, (58993/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 1,8, true⟩, [53, 37, 33, 9, 53], ⟨168, false, (30223/100000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 4,5, false⟩, [54, 1, 17, 61, 20, 63], ⟨457, true, (183691/1000000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 0,3, false⟩, [3, 61, 35, 10, 26, 6, 72], ⟨36, true, (294251/1000000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 3,1, true⟩, [4, 62, 36, 11, 23, 5, 48], ⟨136, true, (2743/10000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 1,8, false⟩, [5, 63, 37, 12, 21, 4], ⟨168, true, (104409/500000)⟩⟩, ⟨.polynomial 97, [2, 44, 68], ⟨35, true, (134347/200000)⟩⟩]
def state39 : List Endpoint := [⟨35, true, (134347/200000)⟩, ⟨168, true, (104409/500000)⟩, ⟨136, true, (2743/10000)⟩, ⟨36, true, (294251/1000000)⟩, ⟨457, true, (183691/1000000)⟩, ⟨168, false, (30223/100000)⟩, ⟨178, true, (58993/250000)⟩, ⟨578, false, (481831/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨35, true, (134347/200000)⟩, ⟨168, true, (104409/500000)⟩, ⟨136, true, (2743/10000)⟩, ⟨457, true, (183691/1000000)⟩, ⟨168, false, (30223/100000)⟩, ⟨578, false, (481831/1000000)⟩, ⟨17, true, (120773/1000000)⟩, ⟨468, true, (67617/500000)⟩, ⟨136, false, (359927/1000000)⟩, ⟨368, true, (19913/200000)⟩, ⟨156, true, (379993/1000000)⟩, ⟨167, true, (28747/250000)⟩, ⟨135, false, (867639/1000000)⟩, ⟨145, false, (468809/1000000)⟩, ⟨134, false, (635273/1000000)⟩, ⟨13, true, (305387/1000000)⟩, ⟨146, true, (19147/125000)⟩, ⟨568, true, (29417/200000)⟩, ⟨346, true, (12217/100000)⟩, ⟨345, true, (132361/1000000)⟩, ⟨358, true, (78/625)⟩, ⟨158, false, (82930772191/100000000000)⟩, ⟨235, false, (747281/1000000)⟩, ⟨58, false, (437778704379/500000000000)⟩, ⟨35, false, (174219/200000)⟩, ⟨678, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 4, 5, 7, 9, 11, 12, 13, 15, 17, 18, 19, 20, 21, 38, 39, 42, 49, 50, 59, 61, 62, 63, 65, 66, 67, 68, 69, 70, 73, 74, 75, 77] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 51, [32, 6, 26], ⟨15, true, (306773/1000000)⟩⟩, ⟨.polynomial 87, [19, 3, 17], ⟨134, true, (274823/500000)⟩⟩, ⟨.polynomial 88, [31, 4, 12], ⟨135, true, (747293/1000000)⟩⟩, ⟨.polynomial 53, [6, 30, 29], ⟨145, true, (369691/1000000)⟩⟩, ⟨.polynomial 54, [20, 11, 5], ⟨148, true, (124307/250000)⟩⟩, ⟨.polynomial 2, [15, 22, 6], ⟨158, true, (91987/125000)⟩⟩, ⟨.polynomial 98, [40, 26, 6, 37, 28], ⟨38, true, (99129/1000000)⟩⟩, ⟨.polynomial 99, [22, 27, 0, 4, 31], ⟨138, true, (16099/125000)⟩⟩]
def state40 : List Endpoint := [⟨138, true, (16099/125000)⟩, ⟨38, true, (99129/1000000)⟩, ⟨158, true, (91987/125000)⟩, ⟨148, true, (124307/250000)⟩, ⟨145, true, (369691/1000000)⟩, ⟨135, true, (747293/1000000)⟩, ⟨134, true, (274823/500000)⟩, ⟨15, true, (306773/1000000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 61, [27, 0, 38, 5, 22], ⟨358, true, (136233/1000000)⟩⟩, ⟨.polynomial 90, [5, 26, 37, 19, 30], ⟨456, true, (108181/1000000)⟩⟩, ⟨.polynomial 63, [25, 6, 9, 8, 22], ⟨14, true, (324461/1000000)⟩⟩, ⟨.polynomial 100, [26, 6, 0, 3, 25], ⟨18, true, (60961/200000)⟩⟩, ⟨.polynomial 15, [10, 38, 9, 39, 25], ⟨137, true, (804/3125)⟩⟩, ⟨.polynomial 66, [40, 7, 8, 39, 26], ⟨178, true, (244621/1000000)⟩⟩, ⟨.polynomial 101, [43, 15, 23, 24, 22], ⟨568, true, (159071/1000000)⟩⟩, ⟨.polynomial 102, [25, 40, 0, 26, 19], ⟨567, true, (177449/1000000)⟩⟩]
def state41 : List Endpoint := [⟨567, true, (177449/1000000)⟩, ⟨568, true, (159071/1000000)⟩, ⟨178, true, (244621/1000000)⟩, ⟨137, true, (804/3125)⟩, ⟨18, true, (60961/200000)⟩, ⟨14, true, (324461/1000000)⟩, ⟨456, true, (108181/1000000)⟩, ⟨358, true, (136233/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 103, [9, 10, 4, 7, 39], ⟨138, true, (130743/1000000)⟩⟩, ⟨.polynomial 104, [0, 42, 26, 3, 21], ⟨378, true, (120817/1000000)⟩⟩, ⟨.polynomial 105, [2, 1, 43, 15, 3, 5, 23], ⟨136, true, (11093/40000)⟩⟩, ⟨.polynomial 72, [15, 28, 14, 48, 47, 0, 40], ⟨346, true, (32811/250000)⟩⟩, ⟨.polynomial 73, [49, 15, 29, 16, 11, 36, 34], ⟨568, true, (8179/50000)⟩⟩, ⟨.polynomial 92, [18, 54, 20, 1, 36, 11, 45], ⟨146, true, (20491/125000)⟩⟩, ⟨.polynomial 30, [19, 47, 5, 6, 13, 33, 43], ⟨367, true, (130667/1000000)⟩⟩, ⟨.polynomial 84, [19, 48, 49, 30, 50, 2, 27], ⟨457, true, (205707/1000000)⟩⟩]
def state42 : List Endpoint := [⟨457, true, (205707/1000000)⟩, ⟨367, true, (130667/1000000)⟩, ⟨146, true, (20491/125000)⟩, ⟨568, true, (8179/50000)⟩, ⟨346, true, (32811/250000)⟩, ⟨136, true, (11093/40000)⟩, ⟨378, true, (120817/1000000)⟩, ⟨138, true, (130743/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨457, true, (205707/1000000)⟩, ⟨367, true, (130667/1000000)⟩, ⟨146, true, (20491/125000)⟩, ⟨346, true, (32811/250000)⟩, ⟨378, true, (120817/1000000)⟩, ⟨178, true, (244621/1000000)⟩, ⟨135, true, (747293/1000000)⟩, ⟨578, false, (481831/1000000)⟩, ⟨156, true, (379993/1000000)⟩, ⟨678, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 4, 6, 10, 21, 29, 34, 49, 50, 51, 53] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.polynomial 95, [6, 9, 8, 4, 12, 5, 7], ⟨136, true, (143367/500000)⟩⟩, ⟨.polynomial 78, [4, 0, 3], ⟨134, true, (290953/500000)⟩⟩, ⟨.polynomial 40, [2, 13, 12], ⟨145, true, (391707/1000000)⟩⟩, ⟨.polynomial 46, [0], ⟨134, false, (608293/1000000)⟩⟩, ⟨.polynomial 46, [2], ⟨145, false, (209047/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,1, false⟩, [1, 7, 4, 8, 1], ⟨136, false, (313121/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [1, 16, 17, 6, 9, 18, 0], ⟨367, false, (123941/1000000)⟩⟩]
def state43 : List Endpoint := [⟨367, false, (123941/1000000)⟩, ⟨136, false, (313121/1000000)⟩, ⟨145, false, (209047/500000)⟩, ⟨134, false, (608293/1000000)⟩, ⟨145, true, (391707/1000000)⟩, ⟨134, true, (290953/500000)⟩, ⟨136, true, (143367/500000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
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
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6))) : False := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hAEP hAQS hBEP hBFP hBQS hCFP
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
  have hkept29 := retain_endpoints hstate28 retainChecked29
  have hstate29 := replayWithCorners_sound hs hx hr hkept29 checked29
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
  have hkept40 := retain_endpoints hstate39 retainChecked40
  have hstate40 := replayWithCorners_sound hs hx hr hkept40 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hkept43 := retain_endpoints hstate42 retainChecked43
  have hstate43 := replayWithCorners_sound hs hx hr hkept43 checked43
  exact false_of_endpoints (index := areaIndex (3,6,7))
    (l := 8) (u := 0) (low := (130667/1000000)) (high := (123941/1000000))
    hstate43 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 6)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6))) : False := by
  have hbox := BoundsRmmpmppmp.bounds_hold p hc  hEHQ hAFP hAFQ hAEP hAQS hBEP hBFP hBQS
  exact Stage0.excluded p hc hbox hEHQ hAFP hAFQ hAEP hAQS hBEP hBFP hBQS hCFP

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_SH.Rmmpmppmpp
