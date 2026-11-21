module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCSH
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCSHBoundsRpmppmppp

/-! The scalar contradiction of the BC/SH route Rpmppmpppp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_SH.Rpmppmpppp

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

open MixedSigns.BC_SH (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (2,9,6) false, Bracket.fact (6,8,2) false, Bracket.fact (7,4,0) false, Bracket.fact (7,8,9) true, Bracket.fact (2,7,5) false, Bracket.fact (6,8,9) true, Bracket.fact (1,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,5,7) true, Bracket.fact (3,5,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) true, Bracket.fact (0,7,9) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hbox : BoundsRpmppmppp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) true :: Bracket.fact (0,7,9) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppp.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-5970325479/125000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppp.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-28929942219/200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppp.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((5351211519/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,7,8) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppp.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-2544542959/31250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,4,7) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppp.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-39618205059/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,7,8) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppp.Stage1.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-23113797873/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (3,5,6) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppp.Stage1.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-45756124761/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (3,5,7) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppp.Stage1.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-45921/200000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (4,1,6) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppp.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-9262380837/40000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (4,6,9) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppp.Stage1.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-2551663883/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (4,7,9) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppp.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-177895091173/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (5,6,8) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppp.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-149879529951/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (5,7,8) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    apply Bracket.fact_intro (1,6,8) true
    have hl := p.domain.abs_clearance (a := 1) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppp.Stage1.terminalBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((-2754197193/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (1,6,8) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppp.Stage1.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-30023710449/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (6,8,9) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  let tb18 := (Bracket.fact (6,8,2) false) :: (Bracket.fact (7,4,0) false) :: (Bracket.fact (7,8,9) true) :: (Bracket.fact (2,7,5) false) :: tb14
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .hull 5, .central true, .hull 4, false, true⟩, ⟨0, .central true, .hull 4, .hull 5, false, false⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩]) ht14 (by rfl)
  have hf18 : SFact.Holds W (Bracket.fact (2,9,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 1) (V 6) (V 7) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 7 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 6 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hfar hnear
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 9 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,6)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (1,2,6)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (2,9,6) false
    exact h
  let tb19 := (Bracket.fact (2,9,6) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  exact ht19

def seeds : List Endpoint := [⟨159, false, (140903082023/500000000000)⟩, ⟨139, false, (12535166059/20000000000)⟩, ⟨138, false, (150891418677/250000000000)⟩, ⟨358, false, (42001276833/125000000000)⟩, ⟨135, false, (83777/100000)⟩, ⟨134, false, (211620774683/250000000000)⟩, ⟨345, false, (9408608167/25000000000)⟩, ⟨129, false, (60876373307/125000000000)⟩, ⟨259, false, (711887/1000000)⟩, ⟨256, false, (260362900069/1000000000000)⟩, ⟨125, false, (197666620039/250000000000)⟩, ⟨124, false, (432703915653/500000000000)⟩, ⟨239, false, (711887/1000000)⟩, ⟨236, false, (266628021319/1000000000000)⟩, ⟨59, false, (154726503789/250000000000)⟩, ⟨15, false, (7736554619/12500000000)⟩, ⟨39, false, (7921504937/10000000000)⟩, ⟨38, false, (4887359427/10000000000)⟩, ⟨13, false, (7736554619/12500000000)⟩, ⟨35, false, (83777/100000)⟩, ⟨34, false, (38483016509/50000000000)⟩, ⟨29, false, (15058799651/31250000000)⟩, ⟨28, false, (45825850983/100000000000)⟩, ⟨25, false, (39241011577/62500000000)⟩, ⟨24, false, (309126327961/500000000000)⟩, ⟨23, false, (18595200327/62500000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (42774132507/125000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (37428440439/250000000000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (38740783363/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (302071/500000)⟩, ⟨345, true, (16223/100000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨258, true, (132153690949/500000000000)⟩, ⟨257, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (22073614051/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨235, true, (247293/1000000)⟩, ⟨234, true, (74700043803/500000000000)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨58, true, (116559042081/250000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (11516983491/50000000000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (10533671659/15625000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppmppp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,9) false (140903082023/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppp.Stage1.terminalBox 5 1 9 false
              [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12])] ((140903082023/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (12535166059/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppp.Stage1.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((12535166059/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (150891418677/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppp.Stage1.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((150891418677/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (42001276833/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppp.Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((42001276833/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (83777/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppp.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((83777/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (211620774683/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppp.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((211620774683/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (9408608167/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppp.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((9408608167/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (60876373307/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppp.Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((60876373307/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (711887/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppp.Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((711887/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,6) true (260362900069/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppp.Stage1.terminalBox 2 5 6 true
              [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1])] ((260362900069/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (197666620039/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppp.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((197666620039/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (432703915653/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppp.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((432703915653/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (711887/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppp.Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((711887/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,6) true (266628021319/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppp.Stage1.terminalBox 2 3 6 true
              [(1,[2, 7]), (-1,[1, 7])] ((266628021319/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (154726503789/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppp.Stage1.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((154726503789/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (7736554619/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppp.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((7736554619/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (7921504937/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppp.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((7921504937/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (4887359427/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppp.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((4887359427/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (7736554619/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppp.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((7736554619/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (83777/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppp.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((83777/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (38483016509/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppp.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((38483016509/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (15058799651/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppp.Stage1.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((15058799651/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (45825850983/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppp.Stage1.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((45825850983/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (39241011577/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppp.Stage1.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((39241011577/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (309126327961/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppp.Stage1.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((309126327961/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,3) true (18595200327/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppp.Stage1.terminalBox 0 2 3 true
              [(-1,[0, 1]), (1,[0, 2])] ((18595200327/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (42774132507/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppp.Stage1.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-42774132507/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (37428440439/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppp.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-37428440439/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (38740783363/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppp.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-38740783363/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (302071/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppp.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-302071/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (16223/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppp.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-16223/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,8) false (132153690949/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppp.Stage1.terminalBox 2 5 8 true
              [(1,[4, 11]), (-1,[1, 11]), (-1,[10]), (1,[1])] ((-132153690949/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,5) true (22073614051/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppp.Stage1.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-22073614051/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,3,5) true (247293/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppp.Stage1.terminalBox 2 3 5 false
              [(-1,[2]), (1,[1])] ((-247293/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,3,4) true (74700043803/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppp.Stage1.terminalBox 2 3 4 false
              [(-1,[2, 3]), (1,[1, 3])] ((-74700043803/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (116559042081/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppp.Stage1.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-116559042081/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (11516983491/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppp.Stage1.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-11516983491/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (10533671659/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppp.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-10533671659/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (-1,[36, 58]), (1,[38, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,3,5,7,8⟩
def clause : Clause := [[(1,[35, 78]), (-1,[37, 58]), (-1,[38, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,3,5,8,9⟩
def clause : Clause := [[(1,[35, 89]), (-1,[38, 59]), (-1,[39, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,4,5,1,6⟩
def clause : Clause := [[(-1,[245, 126]), (-1,[124, 256]), (1,[246, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨2,5,1,6,7⟩
def clause : Clause := [[(-1,[125, 267]), (-1,[256, 127]), (1,[257, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,2,3,5,7⟩
def clause : Clause := [[(-1,[123, 157]), (-1,[125, 137]), (1,[127, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,2,4,5,7⟩
def clause : Clause := [[(1,[124, 157]), (-1,[125, 147]), (-1,[127, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,2,5,6,7⟩
def clause : Clause := [[(-1,[125, 167]), (-1,[126, 157]), (1,[127, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,3,5,6,9⟩
def clause : Clause := [[(-1,[135, 169]), (-1,[136, 159]), (1,[139, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨6,0,3,1,9⟩
def clause : Clause := [[(-1,[36, 169]), (1,[16, 369]), (-1,[69, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨8,2,3,4,5⟩
def clause : Clause := [[(-1,[238, 458]), (1,[248, 358]), (-1,[258, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 6 3 4 1 8
def clause : Clause := [[(-1,[134, 68]), (-1,[148, 36]), (1,[138, 46]), (-1,[348, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 8 2 5 6 7
def clause : Clause := [[(-1,[256, 78]), (1,[567, 28]), (-1,[267, 58]), (-1,[257, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 8 2 5 6 9
def clause : Clause := [[(-1,[256, 89]), (1,[569, 28]), (-1,[269, 58]), (-1,[259, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 5 0 3 6 8
def clause : Clause := [[(-1,[36, 258]), (1,[368, 25]), (-1,[68, 235]), (-1,[38, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 5 3 1 6 9
def clause : Clause := [[(-1,[136, 259]), (-1,[169, 235]), (1,[369, 125]), (-1,[139, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 6 0 3 5 8
def clause : Clause := [[(1,[35, 268]), (-1,[358, 26]), (-1,[58, 236]), (-1,[38, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 1 0 6 7 9
def clause : Clause := [[(1,[67, 139]), (-1,[679, 13]), (-1,[79, 136]), (-1,[69, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 6 7 3 4 5 1
def clause : Clause := [[(-1,[345, 167]), (-1,[145, 367]), (1,[135, 467]), (-1,[134, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(1,[25]), (-1,[56]), (-1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (2,5,6,7)
def clause : Clause := [[(-1,[256]), (-1,[267]), (1,[257]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.fan (0,5,9) 7
def clause : Clause := [[(1,[59]), (-1,[57]), (-1,[579]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.plucker ⟨3,0,1,6,9⟩
def clause : Clause := [[(1,[13, 369]), (-1,[36, 139]), (-1,[39, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.plucker ⟨9,0,3,6,7⟩
def clause : Clause := [[(-1,[39, 679]), (1,[69, 379]), (-1,[79, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 3 1 0 4 5 7
def clause : Clause := [[(-1,[45, 137]), (-1,[457, 13]), (-1,[57, 134]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 6 7 0 2 5 1
def clause : Clause := [[(-1,[25, 167]), (1,[125, 67]), (-1,[15, 267]), (-1,[12, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 6 7 0 3 5 8
def clause : Clause := [[(1,[35, 678]), (-1,[358, 67]), (-1,[58, 367]), (-1,[38, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [[(1,[25]), (-1,[26]), (-1,[256]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.plucker ⟨2,0,5,6,7⟩
def clause : Clause := [[(-1,[25, 267]), (1,[26, 257]), (-1,[27, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨2,5,6,7,8⟩
def clause : Clause := [[(-1,[256, 278]), (1,[257, 268]), (-1,[258, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause]
theorem clauses_hold (_p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [16, 73, 62], ⟨369, false, (420151/1000000)⟩⟩, ⟨.polynomial 1, [11, 52, 48], ⟨156, false, (604667/1000000)⟩⟩, ⟨.polynomial 2, [12, 48, 34], ⟨257, false, (604667/1000000)⟩⟩, ⟨.polynomial 3, [78, 66, 76, 70, 20], ⟨56, true, (217001/1000000)⟩⟩, ⟨.polynomial 4, [76, 71, 75, 72, 23], ⟨78, true, (582/3125)⟩⟩, ⟨.polynomial 5, [76, 71, 75, 72, 24], ⟨89, true, (479139/1000000)⟩⟩, ⟨.polynomial 6, [60, 53, 59, 57, 16], ⟨246, true, (107593/1000000)⟩⟩, ⟨.polynomial 7, [59, 52, 58, 53, 4], ⟨126, true, (121043/1000000)⟩⟩]
def state0 : List Endpoint := [⟨126, true, (121043/1000000)⟩, ⟨246, true, (107593/1000000)⟩, ⟨89, true, (479139/1000000)⟩, ⟨78, true, (582/3125)⟩, ⟨56, true, (217001/1000000)⟩, ⟨257, false, (604667/1000000)⟩, ⟨156, false, (604667/1000000)⟩, ⟨369, false, (420151/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [83, 49, 79, 51, 28], ⟨358, true, (140267/1000000)⟩⟩, ⟨.polynomial 9, [51, 44, 50, 45, 15], ⟨148, true, (11643/62500)⟩⟩, ⟨.polynomial 10, [68, 42, 62, 48, 14], ⟨127, true, (108011/1000000)⟩⟩, ⟨.polynomial 11, [63, 44, 0, 47, 22], ⟨157, true, (18653/200000)⟩⟩, ⟨.polynomial 12, [64, 41, 4, 0, 10], ⟨127, true, (125409/1000000)⟩⟩, ⟨.polynomial 13, [53, 41, 52, 43, 11], ⟨139, true, (30031/100000)⟩⟩, ⟨.polynomial 14, [87, 42, 76, 53, 13], ⟨16, true, (15439/125000)⟩⟩, ⟨.polynomial 15, [70, 50, 64, 56, 18], ⟨248, true, (49447/500000)⟩⟩]
def state1 : List Endpoint := [⟨248, true, (49447/500000)⟩, ⟨16, true, (15439/125000)⟩, ⟨139, true, (30031/100000)⟩, ⟨127, true, (125409/1000000)⟩, ⟨157, true, (18653/200000)⟩, ⟨127, true, (108011/1000000)⟩, ⟨148, true, (11643/62500)⟩, ⟨358, true, (140267/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [58, 79, 6, 89, 57, 1, 18], ⟨46, true, (17603/125000)⟩⟩, ⟨.polynomial 17, [68, 12, 62, 84, 67, 80, 39], ⟨567, true, (37807/200000)⟩⟩, ⟨.polynomial 18, [69, 12, 62, 85, 66, 81, 40], ⟨569, true, (248477/1000000)⟩⟩, ⟨.polynomial 19, [92, 68, 82, 78, 90, 70, 42], ⟨368, true, (58553/500000)⟩⟩, ⟨.polynomial 20, [59, 68, 48, 79, 6, 71, 30], ⟨369, true, (155401/1000000)⟩⟩, ⟨.polynomial 21, [12, 97, 88, 78, 92, 72, 40], ⟨268, true, (49149/500000)⟩⟩, ⟨.polynomial 22, [48, 96, 83, 61, 84, 60, 23], ⟨67, true, (96597/1000000)⟩⟩, ⟨.polynomial 23, [66, 52, 59, 60, 65, 5, 27], ⟨467, true, (170947/1000000)⟩⟩]
def state2 : List Endpoint := [⟨467, true, (170947/1000000)⟩, ⟨67, true, (96597/1000000)⟩, ⟨268, true, (49149/500000)⟩, ⟨369, true, (155401/1000000)⟩, ⟨368, true, (58553/500000)⟩, ⟨569, true, (248477/1000000)⟩, ⟨567, true, (37807/200000)⟩, ⟨46, true, (17603/125000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [100, 20, 75], ⟨25, true, (403001/1000000)⟩⟩, ⟨.polynomial 25, [98, 10, 64], ⟨13, true, (38689/125000)⟩⟩, ⟨.polynomial 26, [99, 89, 6], ⟨38, true, (151553/500000)⟩⟩, ⟨.polynomial 27, [95, 92, 15], ⟨15, true, (55853/200000)⟩⟩, ⟨.polynomial 28, [21, 73, 4], ⟨247, true, (18577/50000)⟩⟩, ⟨.polynomial 29, [80, 74, 11], ⟨257, true, (75007/200000)⟩⟩, ⟨.polynomial 30, [81, 74, 11], ⟨259, true, (434477/1000000)⟩⟩, ⟨.polynomial 31, [64, 7, 60], ⟨146, true, (356947/1000000)⟩⟩]
def state3 : List Endpoint := [⟨146, true, (356947/1000000)⟩, ⟨259, true, (434477/1000000)⟩, ⟨257, true, (75007/200000)⟩, ⟨247, true, (18577/50000)⟩, ⟨15, true, (55853/200000)⟩, ⟨38, true, (151553/500000)⟩, ⟨13, true, (38689/125000)⟩, ⟨25, true, (403001/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,2,5), 6, 0,9, false⟩, [55, 83, 28, 108, 53, 46], ⟨69, false, (239937/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [56, 84, 29, 109, 6, 88, 24], ⟨368, true, (65561/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,1, false⟩, [56, 12, 97, 110, 6, 86, 65], ⟨156, true, (376203/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [53, 74, 20, 108, 104, 78, 71], ⟨456, true, (82163/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [51, 24, 101, 104, 19, 0, 4], ⟨467, true, (17683/100000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 2,3, true⟩, [4, 63, 98, 14, 62, 50, 49], ⟨237, false, (136323/250000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,9, false⟩, [5, 64, 99, 15, 108, 17], ⟨379, true, (82307/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [6, 65, 100, 16, 108, 3, 73], ⟨457, true, (133439/1000000)⟩⟩]
def state4 : List Endpoint := [⟨457, true, (133439/1000000)⟩, ⟨379, true, (82307/500000)⟩, ⟨237, false, (136323/250000)⟩, ⟨467, true, (17683/100000)⟩, ⟨456, true, (82163/500000)⟩, ⟨156, true, (376203/1000000)⟩, ⟨368, true, (65561/500000)⟩, ⟨69, false, (239937/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨457, true, (133439/1000000)⟩, ⟨379, true, (82307/500000)⟩, ⟨237, false, (136323/250000)⟩, ⟨467, true, (17683/100000)⟩, ⟨156, true, (376203/1000000)⟩, ⟨368, true, (65561/500000)⟩, ⟨259, true, (434477/1000000)⟩, ⟨257, true, (75007/200000)⟩, ⟨247, true, (18577/50000)⟩, ⟨13, true, (38689/125000)⟩, ⟨25, true, (403001/1000000)⟩, ⟨569, true, (248477/1000000)⟩, ⟨567, true, (37807/200000)⟩, ⟨248, true, (49447/500000)⟩, ⟨127, true, (125409/1000000)⟩, ⟨148, true, (11643/62500)⟩, ⟨126, true, (121043/1000000)⟩, ⟨56, true, (217001/1000000)⟩, ⟨159, false, (140903082023/500000000000)⟩, ⟨138, false, (150891418677/250000000000)⟩, ⟨135, false, (83777/100000)⟩, ⟨134, false, (211620774683/250000000000)⟩, ⟨129, false, (60876373307/125000000000)⟩, ⟨259, false, (711887/1000000)⟩, ⟨256, false, (260362900069/1000000000000)⟩, ⟨125, false, (197666620039/250000000000)⟩, ⟨124, false, (432703915653/500000000000)⟩, ⟨239, false, (711887/1000000)⟩, ⟨59, false, (154726503789/250000000000)⟩, ⟨39, false, (7921504937/10000000000)⟩, ⟨13, false, (7736554619/12500000000)⟩, ⟨35, false, (83777/100000)⟩, ⟨34, false, (38483016509/50000000000)⟩, ⟨29, false, (15058799651/31250000000)⟩, ⟨28, false, (45825850983/100000000000)⟩, ⟨24, false, (309126327961/500000000000)⟩, ⟨23, false, (18595200327/62500000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (37428440439/250000000000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (302071/500000)⟩, ⟨345, true, (16223/100000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨258, true, (132153690949/500000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (22073614051/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (247293/1000000)⟩, ⟨234, true, (74700043803/500000000000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (116559042081/250000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (11516983491/50000000000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (10533671659/15625000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 5, 6, 9, 10, 11, 14, 15, 21, 22, 24, 27, 30, 32, 36, 40, 42, 44, 45, 47, 48, 49, 50, 51, 52, 54, 56, 58, 59, 60, 61, 62, 64, 65, 66, 67, 68, 69, 70, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 89, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 103, 104, 105, 107, 108, 109, 110, 113, 115, 116, 117, 118] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [2, 46, 53, 61, 75, 9, 67], ⟨16, true, (64963/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,5, true⟩, [27, 43, 15, 9, 59, 26], ⟨257, false, (559133/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,1, false⟩, [28, 44, 16, 10, 58, 47], ⟨157, true, (3851/40000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [29, 45, 17, 11, 9, 46, 44], ⟨579, true, (4053/31250)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 0,9, false⟩, [29, 8, 20, 59, 37, 32, 70], ⟨69, false, (234987/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,1, true⟩, [30, 2, 19, 12, 31, 50], ⟨147, false, (293911/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [31, 3, 20, 13, 19, 50, 21], ⟨478, true, (68983/500000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 2,1, true⟩, [5, 19, 60, 62, 63, 21], ⟨126, true, (136291/1000000)⟩⟩]
def state5 : List Endpoint := [⟨126, true, (136291/1000000)⟩, ⟨478, true, (68983/500000)⟩, ⟨147, false, (293911/1000000)⟩, ⟨69, false, (234987/500000)⟩, ⟨579, true, (4053/31250)⟩, ⟨157, true, (3851/40000)⟩, ⟨257, false, (559133/1000000)⟩, ⟨16, true, (64963/500000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,5,7), 6, 4,1, true⟩, [6, 20, 61, 63, 34, 53, 2], ⟨146, false, (150377/250000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 5,1, true⟩, [32, 20, 61, 64, 34, 50], ⟨156, false, (285967/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 1,9, false⟩, [33, 21, 62, 65, 32, 28], ⟨169, false, (396581/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,5, true⟩, [2, 51, 14, 53, 69, 36, 35], ⟨257, false, (276151/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [2, 52, 24, 9, 22, 87, 86], ⟨27, true, (8963/62500)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,1, true⟩, [3, 53, 25, 10, 69, 5], ⟨127, true, (13579/100000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 0,3, false⟩, [3, 51, 52, 54, 23, 86, 85], ⟨37, true, (28471/100000)⟩⟩, ⟨.polynomial 32, [87, 14, 63], ⟨13, true, (157963/500000)⟩⟩]
def state6 : List Endpoint := [⟨13, true, (157963/500000)⟩, ⟨37, true, (28471/100000)⟩, ⟨127, true, (13579/100000)⟩, ⟨27, true, (8963/62500)⟩, ⟨257, false, (276151/500000)⟩, ⟨169, false, (396581/1000000)⟩, ⟨156, false, (285967/500000)⟩, ⟨146, false, (150377/250000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 33, [88, 81, 21], ⟨38, true, (158561/500000)⟩⟩, ⟨.polynomial 34, [86, 84, 14], ⟨15, true, (11291/40000)⟩⟩, ⟨.polynomial 35, [87, 82, 14], ⟨59, true, (19731/62500)⟩⟩, ⟨.polynomial 1, [44, 74, 11], ⟨156, false, (17543/31250)⟩⟩, ⟨.polynomial 36, [67, 21, 58], ⟨139, true, (175307/500000)⟩⟩, ⟨.polynomial 4, [6, 89, 4, 90, 52], ⟨78, true, (3873/20000)⟩⟩, ⟨.polynomial 5, [5, 3, 93, 90, 53], ⟨89, true, (20229/40000)⟩⟩, ⟨.polynomial 6, [81, 15, 80, 78, 48], ⟨246, true, (119679/1000000)⟩⟩]
def state7 : List Endpoint := [⟨246, true, (119679/1000000)⟩, ⟨89, true, (20229/40000)⟩, ⟨78, true, (3873/20000)⟩, ⟨139, true, (175307/500000)⟩, ⟨156, false, (17543/31250)⟩, ⟨59, true, (19731/62500)⟩, ⟨15, true, (11291/40000)⟩, ⟨38, true, (158561/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 7, [80, 77, 79, 10, 12], ⟨126, true, (5589/40000)⟩⟩, ⟨.polynomial 8, [98, 74, 8, 76, 57], ⟨358, true, (148303/1000000)⟩⟩, ⟨.polynomial 37, [98, 5, 97, 74, 56], ⟨369, true, (39241/250000)⟩⟩, ⟨.polynomial 38, [90, 42, 84, 76, 48], ⟨248, true, (54563/500000)⟩⟩, ⟨.polynomial 11, [84, 70, 14, 73, 54], ⟨157, true, (98071/1000000)⟩⟩, ⟨.polynomial 12, [85, 69, 4, 0, 9], ⟨127, true, (6969/50000)⟩⟩, ⟨.polynomial 39, [101, 67, 94, 3, 25], ⟨379, true, (168391/1000000)⟩⟩, ⟨.polynomial 16, [81, 96, 46, 103, 80, 30, 50], ⟨46, true, (35453/250000)⟩⟩]
def state8 : List Endpoint := [⟨46, true, (35453/250000)⟩, ⟨379, true, (168391/1000000)⟩, ⟨127, true, (6969/50000)⟩, ⟨157, true, (98071/1000000)⟩, ⟨248, true, (54563/500000)⟩, ⟨369, true, (39241/250000)⟩, ⟨358, true, (148303/1000000)⟩, ⟨126, true, (5589/40000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨46, true, (35453/250000)⟩, ⟨379, true, (168391/1000000)⟩, ⟨127, true, (6969/50000)⟩, ⟨157, true, (98071/1000000)⟩, ⟨248, true, (54563/500000)⟩, ⟨358, true, (148303/1000000)⟩, ⟨126, true, (5589/40000)⟩, ⟨246, true, (119679/1000000)⟩, ⟨89, true, (20229/40000)⟩, ⟨78, true, (3873/20000)⟩, ⟨139, true, (175307/500000)⟩, ⟨15, true, (11291/40000)⟩, ⟨38, true, (158561/500000)⟩, ⟨13, true, (157963/500000)⟩, ⟨27, true, (8963/62500)⟩, ⟨478, true, (68983/500000)⟩, ⟨69, false, (234987/500000)⟩, ⟨16, true, (64963/500000)⟩, ⟨457, true, (133439/1000000)⟩, ⟨259, true, (434477/1000000)⟩, ⟨257, true, (75007/200000)⟩, ⟨25, true, (403001/1000000)⟩, ⟨148, true, (11643/62500)⟩, ⟨56, true, (217001/1000000)⟩, ⟨138, false, (150891418677/250000000000)⟩, ⟨135, false, (83777/100000)⟩, ⟨125, false, (197666620039/250000000000)⟩, ⟨124, false, (432703915653/500000000000)⟩, ⟨239, false, (711887/1000000)⟩, ⟨59, false, (154726503789/250000000000)⟩, ⟨39, false, (7921504937/10000000000)⟩, ⟨13, false, (7736554619/12500000000)⟩, ⟨35, false, (83777/100000)⟩, ⟨34, false, (38483016509/50000000000)⟩, ⟨29, false, (15058799651/31250000000)⟩, ⟨28, false, (45825850983/100000000000)⟩, ⟨24, false, (309126327961/500000000000)⟩, ⟨23, false, (18595200327/62500000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (37428440439/250000000000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (302071/500000)⟩, ⟨345, true, (16223/100000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨258, true, (132153690949/500000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (22073614051/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (247293/1000000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (116559042081/250000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (11516983491/50000000000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (10533671659/15625000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 14, 15, 16, 19, 25, 27, 31, 32, 38, 39, 42, 47, 49, 51, 52, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 17, [56, 9, 54, 68, 20, 65, 35], ⟨567, true, (210029/1000000)⟩⟩, ⟨.polynomial 18, [57, 9, 54, 69, 20, 66, 36], ⟨569, true, (11417/40000)⟩⟩, ⟨.polynomial 20, [51, 21, 42, 65, 12, 58, 28], ⟨369, true, (35921/200000)⟩⟩, ⟨.polynomial 21, [8, 77, 71, 65, 15, 59, 35], ⟨268, true, (51711/500000)⟩⟩, ⟨.polynomial 40, [74, 52, 22, 17, 73, 55, 29], ⟨47, true, (28591/200000)⟩⟩, ⟨.polynomial 41, [26, 46, 16, 59, 80, 4, 31], ⟨67, true, (105307/1000000)⟩⟩, ⟨.polynomial 42, [11, 0, 74, 53, 18, 5, 38], ⟨678, true, (1499/10000)⟩⟩, ⟨.polynomial 23, [59, 48, 53, 54, 58, 6, 32], ⟨467, true, (186087/1000000)⟩⟩]
def state9 : List Endpoint := [⟨467, true, (186087/1000000)⟩, ⟨678, true, (1499/10000)⟩, ⟨67, true, (105307/1000000)⟩, ⟨47, true, (28591/200000)⟩, ⟨268, true, (51711/500000)⟩, ⟨369, true, (35921/200000)⟩, ⟨569, true, (11417/40000)⟩, ⟨567, true, (210029/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 43, [80, 2, 55], ⟨37, true, (291307/1000000)⟩⟩, ⟨.polynomial 28, [16, 63, 1], ⟨247, true, (199383/500000)⟩⟩, ⟨.polynomial 44, [36, 66, 16], ⟨156, false, (278971/500000)⟩⟩, ⟨.polynomial 29, [67, 65, 10], ⟨257, true, (396029/1000000)⟩⟩, ⟨.polynomial 30, [68, 65, 10], ⟨259, true, (18857/40000)⟩⟩, ⟨.polynomial 45, [67, 9, 6], ⟨278, true, (173161/500000)⟩⟩, ⟨.polynomial 46, [17, 13, 55], ⟨156, true, (4011/10000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [51, 22, 15, 89, 27, 75, 65], ⟨368, true, (2131/15625)⟩⟩]
def state10 : List Endpoint := [⟨368, true, (2131/15625)⟩, ⟨156, true, (4011/10000)⟩, ⟨278, true, (173161/500000)⟩, ⟨259, true, (18857/40000)⟩, ⟨257, true, (396029/1000000)⟩, ⟨156, false, (278971/500000)⟩, ⟨247, true, (199383/500000)⟩, ⟨37, true, (291307/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [51, 12, 81, 90, 11, 6, 31], ⟨467, true, (192019/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [48, 66, 34, 89, 87, 69, 63], ⟨456, true, (20557/125000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 2,3, true⟩, [48, 19, 82, 9, 55, 46], ⟨237, false, (540227/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,9, false⟩, [35, 57, 83, 13, 90, 16], ⟨379, true, (172871/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [36, 58, 84, 14, 90, 2, 64], ⟨457, true, (134317/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [2, 68, 75, 83, 96, 34, 88], ⟨16, true, (8211/62500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,5, true⟩, [49, 65, 24, 12, 81, 48], ⟨257, false, (108561/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,1, false⟩, [50, 66, 25, 13, 80, 69], ⟨157, true, (24673/250000)⟩⟩]
def state11 : List Endpoint := [⟨157, true, (24673/250000)⟩, ⟨257, false, (108561/200000)⟩, ⟨16, true, (8211/62500)⟩, ⟨457, true, (134317/1000000)⟩, ⟨379, true, (172871/1000000)⟩, ⟨237, false, (540227/1000000)⟩, ⟨456, true, (20557/125000)⟩, ⟨467, true, (192019/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [51, 67, 26, 14, 11, 68, 66], ⟨579, true, (66833/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 0,9, false⟩, [51, 10, 31, 81, 59, 54, 91], ⟨69, false, (465659/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,1, true⟩, [52, 11, 32, 82, 53, 72], ⟨146, false, (584227/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [53, 3, 29, 15, 31, 72, 49], ⟨478, true, (70869/500000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 0,2, false⟩, [5, 27, 82, 84, 49, 42], ⟨26, true, (93617/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 2,5, true⟩, [6, 28, 83, 85, 6], ⟨256, false, (7493/31250)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 2,1, true⟩, [7, 29, 84, 86, 87, 32], ⟨126, true, (2231/15625)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 2,8, false⟩, [8, 30, 85, 87, 86, 17], ⟨268, true, (5231/50000)⟩⟩]
def state12 : List Endpoint := [⟨268, true, (5231/50000)⟩, ⟨126, true, (2231/15625)⟩, ⟨256, false, (7493/31250)⟩, ⟨26, true, (93617/1000000)⟩, ⟨478, true, (70869/500000)⟩, ⟨146, false, (584227/1000000)⟩, ⟨69, false, (465659/1000000)⟩, ⟨579, true, (66833/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨268, true, (5231/50000)⟩, ⟨126, true, (2231/15625)⟩, ⟨256, false, (7493/31250)⟩, ⟨26, true, (93617/1000000)⟩, ⟨478, true, (70869/500000)⟩, ⟨146, false, (584227/1000000)⟩, ⟨69, false, (465659/1000000)⟩, ⟨579, true, (66833/500000)⟩, ⟨157, true, (24673/250000)⟩, ⟨16, true, (8211/62500)⟩, ⟨457, true, (134317/1000000)⟩, ⟨379, true, (172871/1000000)⟩, ⟨467, true, (192019/1000000)⟩, ⟨368, true, (2131/15625)⟩, ⟨259, true, (18857/40000)⟩, ⟨257, true, (396029/1000000)⟩, ⟨156, false, (278971/500000)⟩, ⟨37, true, (291307/1000000)⟩, ⟨678, true, (1499/10000)⟩, ⟨369, true, (35921/200000)⟩, ⟨567, true, (210029/1000000)⟩, ⟨248, true, (54563/500000)⟩, ⟨25, true, (403001/1000000)⟩, ⟨148, true, (11643/62500)⟩, ⟨56, true, (217001/1000000)⟩, ⟨138, false, (150891418677/250000000000)⟩, ⟨135, false, (83777/100000)⟩, ⟨125, false, (197666620039/250000000000)⟩, ⟨124, false, (432703915653/500000000000)⟩, ⟨239, false, (711887/1000000)⟩, ⟨59, false, (154726503789/250000000000)⟩, ⟨39, false, (7921504937/10000000000)⟩, ⟨13, false, (7736554619/12500000000)⟩, ⟨35, false, (83777/100000)⟩, ⟨34, false, (38483016509/50000000000)⟩, ⟨29, false, (15058799651/31250000000)⟩, ⟨28, false, (45825850983/100000000000)⟩, ⟨24, false, (309126327961/500000000000)⟩, ⟨23, false, (18595200327/62500000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (37428440439/250000000000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (302071/500000)⟩, ⟨345, true, (16223/100000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨258, true, (132153690949/500000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (22073614051/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (247293/1000000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (116559042081/250000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (11516983491/50000000000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (10533671659/15625000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 15, 16, 19, 20, 21, 23, 25, 29, 31, 36, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 2,5, true⟩, [5, 42, 12, 44, 60, 27, 2], ⟨257, false, (270987/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [17, 43, 21, 9, 23, 76, 4], ⟨27, true, (144781/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,1, true⟩, [18, 44, 22, 10, 60, 3], ⟨127, true, (28187/200000)⟩⟩, ⟨.polynomial 47, [6, 27, 60], ⟨25, true, (201809/500000)⟩⟩, ⟨.polynomial 32, [77, 13, 54], ⟨13, true, (4959/15625)⟩⟩, ⟨.polynomial 33, [78, 71, 18], ⟨38, true, (20149/62500)⟩⟩, ⟨.polynomial 34, [76, 74, 14], ⟨15, true, (71173/250000)⟩⟩, ⟨.polynomial 35, [77, 72, 14], ⟨59, true, (159833/500000)⟩⟩]
def state13 : List Endpoint := [⟨59, true, (159833/500000)⟩, ⟨15, true, (71173/250000)⟩, ⟨38, true, (20149/62500)⟩, ⟨13, true, (4959/15625)⟩, ⟨25, true, (201809/500000)⟩, ⟨127, true, (28187/200000)⟩, ⟨27, true, (144781/1000000)⟩, ⟨257, false, (270987/500000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 1, [35, 65, 9], ⟨156, false, (554883/1000000)⟩⟩, ⟨.polynomial 48, [64, 9, 27], ⟨278, true, (1086/3125)⟩⟩, ⟨.polynomial 36, [59, 21, 50], ⟨139, true, (358871/1000000)⟩⟩, ⟨.polynomial 4, [28, 80, 5, 81, 44], ⟨78, true, (39581/200000)⟩⟩, ⟨.polynomial 5, [6, 4, 84, 81, 45], ⟨89, true, (127309/250000)⟩⟩, ⟨.polynomial 49, [9, 68, 11, 70, 12], ⟨26, true, (47051/500000)⟩⟩, ⟨.polynomial 6, [74, 15, 73, 71, 41], ⟨246, true, (121491/1000000)⟩⟩, ⟨.polynomial 7, [73, 70, 72, 12, 14], ⟨126, true, (14327/100000)⟩⟩]
def state14 : List Endpoint := [⟨126, true, (14327/100000)⟩, ⟨246, true, (121491/1000000)⟩, ⟨26, true, (47051/500000)⟩, ⟨89, true, (127309/250000)⟩, ⟨78, true, (39581/200000)⟩, ⟨139, true, (358871/1000000)⟩, ⟨278, true, (1086/3125)⟩, ⟨156, false, (554883/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 50, [73, 6, 72, 71, 15], ⟨268, true, (52493/500000)⟩⟩, ⟨.polynomial 8, [91, 68, 11, 70, 51], ⟨358, true, (37353/250000)⟩⟩, ⟨.polynomial 11, [76, 62, 15, 65, 46], ⟨157, true, (98961/1000000)⟩⟩, ⟨.polynomial 12, [77, 61, 3, 0, 10], ⟨127, true, (35467/250000)⟩⟩, ⟨.polynomial 39, [92, 59, 85, 39, 26], ⟨379, true, (174473/1000000)⟩⟩, ⟨.polynomial 16, [73, 87, 44, 94, 72, 30, 46], ⟨46, true, (28407/200000)⟩⟩, ⟨.polynomial 17, [79, 10, 77, 91, 37, 88, 58], ⟨567, true, (215153/1000000)⟩⟩, ⟨.polynomial 18, [80, 10, 77, 92, 37, 89, 59], ⟨569, true, (73409/250000)⟩⟩]
def state15 : List Endpoint := [⟨569, true, (73409/250000)⟩, ⟨567, true, (215153/1000000)⟩, ⟨46, true, (28407/200000)⟩, ⟨379, true, (174473/1000000)⟩, ⟨127, true, (35467/250000)⟩, ⟨157, true, (98961/1000000)⟩, ⟨358, true, (37353/250000)⟩, ⟨268, true, (52493/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 20, [74, 38, 65, 88, 13, 81, 51], ⟨369, true, (92461/500000)⟩⟩, ⟨.polynomial 40, [96, 74, 35, 20, 95, 77, 51], ⟨47, true, (71759/500000)⟩⟩, ⟨.polynomial 41, [22, 68, 19, 81, 101, 3, 53], ⟨67, true, (106267/1000000)⟩⟩, ⟨.polynomial 42, [9, 0, 96, 75, 21, 4, 60], ⟨678, true, (76751/500000)⟩⟩, ⟨.polynomial 24, [14, 52, 85], ⟨25, true, (404103/1000000)⟩⟩, ⟨.polynomial 43, [102, 2, 77], ⟨37, true, (292267/1000000)⟩⟩, ⟨.polynomial 28, [15, 85, 42], ⟨247, true, (40651/100000)⟩⟩, ⟨.polynomial 44, [58, 88, 15], ⟨156, false, (554397/1000000)⟩⟩]
def state16 : List Endpoint := [⟨156, false, (554397/1000000)⟩, ⟨247, true, (40651/100000)⟩, ⟨37, true, (292267/1000000)⟩, ⟨25, true, (404103/1000000)⟩, ⟨678, true, (76751/500000)⟩, ⟨67, true, (106267/1000000)⟩, ⟨47, true, (71759/500000)⟩, ⟨369, true, (92461/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 29, [89, 87, 9], ⟨257, true, (401153/1000000)⟩⟩, ⟨.polynomial 30, [90, 87, 9], ⟨259, true, (119909/250000)⟩⟩, ⟨.polynomial 45, [89, 17, 6], ⟨278, true, (5492/15625)⟩⟩, ⟨.polynomial 46, [16, 12, 77], ⟨156, true, (203557/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [73, 21, 14, 22, 30, 97, 87], ⟨368, true, (5523/40000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [73, 20, 103, 23, 11, 6, 41], ⟨467, true, (195879/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [70, 88, 47, 111, 109, 91, 85], ⟨456, true, (32897/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 2,3, true⟩, [70, 18, 104, 9, 77, 68], ⟨237, false, (268523/500000)⟩⟩]
def state17 : List Endpoint := [⟨237, false, (268523/500000)⟩, ⟨456, true, (32897/200000)⟩, ⟨467, true, (195879/1000000)⟩, ⟨368, true, (5523/40000)⟩, ⟨156, true, (203557/500000)⟩, ⟨278, true, (5492/15625)⟩, ⟨259, true, (119909/250000)⟩, ⟨257, true, (401153/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨237, false, (268523/500000)⟩, ⟨456, true, (32897/200000)⟩, ⟨467, true, (195879/1000000)⟩, ⟨368, true, (5523/40000)⟩, ⟨156, true, (203557/500000)⟩, ⟨278, true, (5492/15625)⟩, ⟨259, true, (119909/250000)⟩, ⟨257, true, (401153/1000000)⟩, ⟨156, false, (554397/1000000)⟩, ⟨247, true, (40651/100000)⟩, ⟨37, true, (292267/1000000)⟩, ⟨25, true, (404103/1000000)⟩, ⟨678, true, (76751/500000)⟩, ⟨67, true, (106267/1000000)⟩, ⟨369, true, (92461/500000)⟩, ⟨567, true, (215153/1000000)⟩, ⟨127, true, (35467/250000)⟩, ⟨126, true, (14327/100000)⟩, ⟨13, true, (4959/15625)⟩, ⟨27, true, (144781/1000000)⟩, ⟨69, false, (465659/1000000)⟩, ⟨248, true, (54563/500000)⟩, ⟨148, true, (11643/62500)⟩, ⟨56, true, (217001/1000000)⟩, ⟨138, false, (150891418677/250000000000)⟩, ⟨135, false, (83777/100000)⟩, ⟨125, false, (197666620039/250000000000)⟩, ⟨124, false, (432703915653/500000000000)⟩, ⟨239, false, (711887/1000000)⟩, ⟨59, false, (154726503789/250000000000)⟩, ⟨39, false, (7921504937/10000000000)⟩, ⟨13, false, (7736554619/12500000000)⟩, ⟨35, false, (83777/100000)⟩, ⟨34, false, (38483016509/50000000000)⟩, ⟨29, false, (15058799651/31250000000)⟩, ⟨28, false, (45825850983/100000000000)⟩, ⟨24, false, (309126327961/500000000000)⟩, ⟨23, false, (18595200327/62500000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (37428440439/250000000000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (302071/500000)⟩, ⟨345, true, (16223/100000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨258, true, (132153690949/500000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (22073614051/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (247293/1000000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (116559042081/250000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (11516983491/50000000000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (10533671659/15625000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 20, 24, 35, 38, 46, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 3,9, false⟩, [20, 38, 64, 13, 71, 14], ⟨379, true, (35107/200000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [21, 39, 65, 14, 71, 2, 45], ⟨457, true, (26941/200000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [2, 49, 56, 64, 76, 20, 69], ⟨16, true, (26371/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,5, true⟩, [30, 46, 19, 12, 62, 29], ⟨257, false, (269949/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,1, false⟩, [31, 47, 20, 13, 61, 50], ⟨157, true, (49561/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [32, 48, 21, 14, 11, 49, 47], ⟨579, true, (134549/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 0,9, false⟩, [32, 10, 23, 62, 40, 35, 72], ⟨69, false, (464617/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,1, true⟩, [33, 11, 24, 63, 34, 53], ⟨146, false, (23187/40000)⟩⟩]
def state18 : List Endpoint := [⟨146, false, (23187/40000)⟩, ⟨69, false, (464617/1000000)⟩, ⟨579, true, (134549/1000000)⟩, ⟨157, true, (49561/500000)⟩, ⟨257, false, (269949/500000)⟩, ⟨16, true, (26371/200000)⟩, ⟨457, true, (26941/200000)⟩, ⟨379, true, (35107/200000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [34, 3, 24, 15, 29, 53, 30], ⟨478, true, (8897/62500)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 0,2, false⟩, [5, 24, 63, 65, 20, 28], ⟨26, true, (94547/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 2,5, true⟩, [6, 25, 64, 66, 6], ⟨256, false, (46349/200000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 2,1, true⟩, [7, 26, 65, 67, 68, 27], ⟨126, true, (71991/500000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 2,8, false⟩, [8, 27, 66, 68, 67, 17], ⟨268, true, (106073/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,5, true⟩, [5, 54, 15, 56, 72, 39, 2], ⟨257, false, (134683/250000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [22, 55, 29, 9, 25, 88, 4], ⟨27, true, (18183/125000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,1, true⟩, [23, 56, 30, 10, 72, 3], ⟨127, true, (142161/1000000)⟩⟩]
def state19 : List Endpoint := [⟨127, true, (142161/1000000)⟩, ⟨27, true, (18183/125000)⟩, ⟨257, false, (134683/250000)⟩, ⟨268, true, (106073/1000000)⟩, ⟨126, true, (71991/500000)⟩, ⟨256, false, (46349/200000)⟩, ⟨26, true, (94547/1000000)⟩, ⟨478, true, (8897/62500)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 47, [6, 39, 72], ⟨25, true, (101137/250000)⟩⟩, ⟨.polynomial 32, [89, 14, 66], ⟨13, true, (63571/200000)⟩⟩, ⟨.polynomial 33, [90, 83, 21], ⟨38, true, (12963/40000)⟩⟩, ⟨.polynomial 34, [88, 86, 14], ⟨15, true, (142561/500000)⟩⟩, ⟨.polynomial 35, [89, 84, 14], ⟨59, true, (320549/1000000)⟩⟩, ⟨.polynomial 1, [47, 77, 9], ⟨156, false, (110737/200000)⟩⟩, ⟨.polynomial 48, [76, 9, 34], ⟨278, true, (14103/40000)⟩⟩, ⟨.polynomial 36, [71, 22, 62], ⟨139, true, (72307/200000)⟩⟩]
def state20 : List Endpoint := [⟨139, true, (72307/200000)⟩, ⟨278, true, (14103/40000)⟩, ⟨156, false, (110737/200000)⟩, ⟨59, true, (320549/1000000)⟩, ⟨15, true, (142561/500000)⟩, ⟨38, true, (12963/40000)⟩, ⟨13, true, (63571/200000)⟩, ⟨25, true, (101137/250000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 4, [34, 92, 5, 93, 56], ⟨78, true, (198627/1000000)⟩⟩, ⟨.polynomial 5, [6, 4, 96, 93, 57], ⟨89, true, (510223/1000000)⟩⟩, ⟨.polynomial 49, [9, 80, 11, 82, 12], ⟨26, true, (94947/1000000)⟩⟩, ⟨.polynomial 6, [86, 15, 85, 83, 53], ⟨246, true, (60913/500000)⟩⟩, ⟨.polynomial 7, [85, 82, 84, 12, 14], ⟨126, true, (18043/125000)⟩⟩, ⟨.polynomial 50, [85, 6, 84, 83, 15], ⟨268, true, (10649/100000)⟩⟩, ⟨.polynomial 8, [103, 80, 11, 82, 63], ⟨358, true, (18721/125000)⟩⟩, ⟨.polynomial 11, [88, 74, 15, 77, 58], ⟨157, true, (99173/1000000)⟩⟩]
def state21 : List Endpoint := [⟨157, true, (99173/1000000)⟩, ⟨358, true, (18721/125000)⟩, ⟨268, true, (10649/100000)⟩, ⟨126, true, (18043/125000)⟩, ⟨246, true, (60913/500000)⟩, ⟨26, true, (94947/1000000)⟩, ⟨89, true, (510223/1000000)⟩, ⟨78, true, (198627/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 12, [89, 73, 3, 0, 10], ⟨127, true, (71211/500000)⟩⟩, ⟨.polynomial 39, [104, 71, 97, 47, 26], ⟨379, true, (175929/1000000)⟩⟩, ⟨.polynomial 16, [85, 99, 56, 106, 84, 31, 58], ⟨46, true, (142109/1000000)⟩⟩, ⟨.polynomial 17, [91, 10, 89, 103, 42, 100, 70], ⟨567, true, (216339/1000000)⟩⟩, ⟨.polynomial 18, [92, 10, 89, 104, 42, 101, 71], ⟨569, true, (295503/1000000)⟩⟩, ⟨.polynomial 20, [86, 43, 77, 100, 13, 93, 63], ⟨369, true, (186201/1000000)⟩⟩, ⟨.polynomial 40, [108, 86, 36, 20, 107, 89, 63], ⟨47, true, (71871/500000)⟩⟩, ⟨.polynomial 41, [22, 80, 19, 93, 113, 3, 65], ⟨67, true, (53283/500000)⟩⟩]
def state22 : List Endpoint := [⟨67, true, (53283/500000)⟩, ⟨47, true, (71871/500000)⟩, ⟨369, true, (186201/1000000)⟩, ⟨569, true, (295503/1000000)⟩, ⟨567, true, (216339/1000000)⟩, ⟨46, true, (142109/1000000)⟩, ⟨379, true, (175929/1000000)⟩, ⟨127, true, (71211/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨67, true, (53283/500000)⟩, ⟨47, true, (71871/500000)⟩, ⟨369, true, (186201/1000000)⟩, ⟨569, true, (295503/1000000)⟩, ⟨567, true, (216339/1000000)⟩, ⟨46, true, (142109/1000000)⟩, ⟨379, true, (175929/1000000)⟩, ⟨127, true, (71211/500000)⟩, ⟨157, true, (99173/1000000)⟩, ⟨358, true, (18721/125000)⟩, ⟨268, true, (10649/100000)⟩, ⟨126, true, (18043/125000)⟩, ⟨246, true, (60913/500000)⟩, ⟨26, true, (94947/1000000)⟩, ⟨38, true, (12963/40000)⟩, ⟨13, true, (63571/200000)⟩, ⟨27, true, (18183/125000)⟩, ⟨257, false, (134683/250000)⟩, ⟨478, true, (8897/62500)⟩, ⟨69, false, (464617/1000000)⟩, ⟨16, true, (26371/200000)⟩, ⟨467, true, (195879/1000000)⟩, ⟨248, true, (54563/500000)⟩, ⟨148, true, (11643/62500)⟩, ⟨56, true, (217001/1000000)⟩, ⟨138, false, (150891418677/250000000000)⟩, ⟨135, false, (83777/100000)⟩, ⟨125, false, (197666620039/250000000000)⟩, ⟨124, false, (432703915653/500000000000)⟩, ⟨239, false, (711887/1000000)⟩, ⟨59, false, (154726503789/250000000000)⟩, ⟨39, false, (7921504937/10000000000)⟩, ⟨13, false, (7736554619/12500000000)⟩, ⟨35, false, (83777/100000)⟩, ⟨34, false, (38483016509/50000000000)⟩, ⟨29, false, (15058799651/31250000000)⟩, ⟨28, false, (45825850983/100000000000)⟩, ⟨24, false, (309126327961/500000000000)⟩, ⟨23, false, (18595200327/62500000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (37428440439/250000000000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (302071/500000)⟩, ⟨345, true, (16223/100000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨258, true, (132153690949/500000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (22073614051/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (247293/1000000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (116559042081/250000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (11516983491/50000000000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (10533671659/15625000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 21, 22, 25, 26, 31, 33, 37, 42, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 42, [9, 0, 69, 48, 14, 4, 33], ⟨678, true, (154493/1000000)⟩⟩, ⟨.polynomial 24, [14, 25, 58], ⟨25, true, (101237/250000)⟩⟩, ⟨.polynomial 43, [75, 2, 50], ⟨37, true, (146283/500000)⟩⟩, ⟨.polynomial 28, [15, 58, 24], ⟨247, true, (82141/200000)⟩⟩, ⟨.polynomial 44, [31, 61, 15], ⟨156, false, (553323/1000000)⟩⟩, ⟨.polynomial 29, [22, 60, 9], ⟨256, false, (229393/1000000)⟩⟩, ⟨.polynomial 29, [63, 61, 10], ⟨257, true, (402339/1000000)⟩⟩, ⟨.polynomial 30, [64, 61, 10], ⟨259, true, (481503/1000000)⟩⟩]
def state23 : List Endpoint := [⟨259, true, (481503/1000000)⟩, ⟨257, true, (402339/1000000)⟩, ⟨256, false, (229393/1000000)⟩, ⟨156, false, (553323/1000000)⟩, ⟨247, true, (82141/200000)⟩, ⟨37, true, (146283/500000)⟩, ⟨25, true, (101237/250000)⟩, ⟨678, true, (154493/1000000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 45, [63, 18, 7], ⟨278, true, (353983/1000000)⟩⟩, ⟨.polynomial 46, [17, 13, 51], ⟨156, true, (6383/15625)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [47, 22, 15, 23, 24, 71, 61], ⟨368, true, (138533/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [47, 21, 77, 24, 12, 7, 29], ⟨467, true, (39427/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [44, 62, 32, 85, 83, 65, 59], ⟨456, true, (32899/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 2,3, true⟩, [44, 19, 78, 10, 51, 42], ⟨237, false, (134071/250000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,9, false⟩, [33, 53, 79, 14, 86, 16], ⟨379, true, (35237/200000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [34, 54, 80, 15, 86, 2, 60], ⟨457, true, (134801/1000000)⟩⟩]
def state24 : List Endpoint := [⟨457, true, (134801/1000000)⟩, ⟨379, true, (35237/200000)⟩, ⟨237, false, (134071/250000)⟩, ⟨456, true, (32899/200000)⟩, ⟨467, true, (39427/200000)⟩, ⟨368, true, (138533/1000000)⟩, ⟨156, true, (6383/15625)⟩, ⟨278, true, (353983/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [2, 64, 71, 79, 91, 31, 84], ⟨16, true, (131993/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,1, false⟩, [45, 61, 24, 13, 75, 64], ⟨157, true, (49609/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [46, 62, 25, 14, 10, 63, 61], ⟨579, true, (539/4000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 0,9, false⟩, [46, 9, 30, 76, 54, 49, 86], ⟨69, false, (232187/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,1, true⟩, [47, 10, 31, 77, 48, 67], ⟨146, false, (578297/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [48, 3, 28, 14, 43, 67, 44], ⟨478, true, (71247/500000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 0,2, false⟩, [39, 26, 77, 79, 20, 38], ⟨26, true, (11877/125000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 2,1, true⟩, [40, 27, 78, 80, 81, 30], ⟨126, true, (144389/1000000)⟩⟩]
def state25 : List Endpoint := [⟨126, true, (144389/1000000)⟩, ⟨26, true, (11877/125000)⟩, ⟨478, true, (71247/500000)⟩, ⟨146, false, (578297/1000000)⟩, ⟨69, false, (232187/500000)⟩, ⟨579, true, (539/4000)⟩, ⟨157, true, (49609/500000)⟩, ⟨16, true, (131993/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(2,5,7), 6, 2,8, false⟩, [41, 28, 79, 81, 80, 15], ⟨268, true, (106733/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,5, true⟩, [4, 67, 13, 69, 85, 52, 19], ⟨257, false, (268877/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [21, 68, 30, 8, 24, 101, 3], ⟨27, true, (2278/15625)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,1, true⟩, [22, 69, 31, 9, 85, 3], ⟨127, true, (28507/200000)⟩⟩, ⟨.polynomial 47, [5, 52, 85], ⟨25, true, (405017/1000000)⟩⟩, ⟨.polynomial 32, [102, 12, 79], ⟨13, true, (317993/1000000)⟩⟩, ⟨.polynomial 33, [103, 96, 19], ⟨38, true, (324533/1000000)⟩⟩, ⟨.polynomial 34, [101, 99, 13], ⟨15, true, (142609/500000)⟩⟩]
def state26 : List Endpoint := [⟨15, true, (142609/500000)⟩, ⟨38, true, (324533/1000000)⟩, ⟨13, true, (317993/1000000)⟩, ⟨25, true, (405017/1000000)⟩, ⟨127, true, (28507/200000)⟩, ⟨27, true, (2278/15625)⟩, ⟨257, false, (268877/500000)⟩, ⟨268, true, (106733/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨15, true, (142609/500000)⟩, ⟨38, true, (324533/1000000)⟩, ⟨13, true, (317993/1000000)⟩, ⟨25, true, (405017/1000000)⟩, ⟨127, true, (28507/200000)⟩, ⟨27, true, (2278/15625)⟩, ⟨257, false, (268877/500000)⟩, ⟨268, true, (106733/1000000)⟩, ⟨126, true, (144389/1000000)⟩, ⟨478, true, (71247/500000)⟩, ⟨69, false, (232187/500000)⟩, ⟨579, true, (539/4000)⟩, ⟨16, true, (131993/1000000)⟩, ⟨457, true, (134801/1000000)⟩, ⟨379, true, (35237/200000)⟩, ⟨467, true, (39427/200000)⟩, ⟨259, true, (481503/1000000)⟩, ⟨257, true, (402339/1000000)⟩, ⟨37, true, (146283/500000)⟩, ⟨678, true, (154493/1000000)⟩, ⟨369, true, (186201/1000000)⟩, ⟨248, true, (54563/500000)⟩, ⟨148, true, (11643/62500)⟩, ⟨56, true, (217001/1000000)⟩, ⟨138, false, (150891418677/250000000000)⟩, ⟨135, false, (83777/100000)⟩, ⟨125, false, (197666620039/250000000000)⟩, ⟨124, false, (432703915653/500000000000)⟩, ⟨239, false, (711887/1000000)⟩, ⟨59, false, (154726503789/250000000000)⟩, ⟨39, false, (7921504937/10000000000)⟩, ⟨13, false, (7736554619/12500000000)⟩, ⟨35, false, (83777/100000)⟩, ⟨34, false, (38483016509/50000000000)⟩, ⟨29, false, (15058799651/31250000000)⟩, ⟨28, false, (45825850983/100000000000)⟩, ⟨24, false, (309126327961/500000000000)⟩, ⟨23, false, (18595200327/62500000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (37428440439/250000000000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (302071/500000)⟩, ⟨345, true, (16223/100000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨258, true, (132153690949/500000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (22073614051/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (247293/1000000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (116559042081/250000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (11516983491/50000000000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (10533671659/15625000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13, 15, 16, 17, 20, 24, 25, 29, 31, 34, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 35, [69, 64, 11], ⟨59, true, (1283/4000)⟩⟩, ⟨.polynomial 1, [27, 57, 9], ⟨156, false, (276639/500000)⟩⟩, ⟨.polynomial 48, [56, 9, 21], ⟨278, true, (177113/500000)⟩⟩, ⟨.polynomial 36, [51, 17, 42], ⟨139, true, (72437/200000)⟩⟩, ⟨.polynomial 4, [22, 72, 5, 73, 36], ⟨78, true, (39769/200000)⟩⟩, ⟨.polynomial 5, [6, 4, 76, 73, 37], ⟨89, true, (127619/250000)⟩⟩, ⟨.polynomial 49, [9, 60, 11, 62, 12], ⟨26, true, (95257/1000000)⟩⟩, ⟨.polynomial 6, [66, 15, 65, 63, 33], ⟨246, true, (6097/50000)⟩⟩]
def state27 : List Endpoint := [⟨246, true, (6097/50000)⟩, ⟨26, true, (95257/1000000)⟩, ⟨89, true, (127619/250000)⟩, ⟨78, true, (39769/200000)⟩, ⟨139, true, (72437/200000)⟩, ⟨278, true, (177113/500000)⟩, ⟨156, false, (276639/500000)⟩, ⟨59, true, (1283/4000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 7, [65, 62, 64, 12, 14], ⟨126, true, (144671/1000000)⟩⟩, ⟨.polynomial 50, [65, 6, 64, 63, 15], ⟨268, true, (10697/100000)⟩⟩, ⟨.polynomial 8, [83, 60, 11, 62, 43], ⟨358, true, (29973/200000)⟩⟩, ⟨.polynomial 11, [68, 54, 15, 57, 38], ⟨157, true, (49619/500000)⟩⟩, ⟨.polynomial 12, [69, 53, 3, 0, 10], ⟨127, true, (71301/500000)⟩⟩, ⟨.polynomial 39, [84, 51, 77, 33, 23], ⟨379, true, (176277/1000000)⟩⟩, ⟨.polynomial 16, [65, 79, 36, 86, 64, 26, 38], ⟨46, true, (14213/100000)⟩⟩, ⟨.polynomial 17, [71, 10, 69, 83, 32, 80, 50], ⟨567, true, (13539/62500)⟩⟩]
def state28 : List Endpoint := [⟨567, true, (13539/62500)⟩, ⟨46, true, (14213/100000)⟩, ⟨379, true, (176277/1000000)⟩, ⟨127, true, (71301/500000)⟩, ⟨157, true, (49619/500000)⟩, ⟨358, true, (29973/200000)⟩, ⟨268, true, (10697/100000)⟩, ⟨126, true, (144671/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 18, [72, 10, 69, 84, 32, 81, 51], ⟨569, true, (295933/1000000)⟩⟩, ⟨.polynomial 20, [66, 33, 57, 80, 13, 73, 43], ⟨369, true, (93249/500000)⟩⟩, ⟨.polynomial 40, [88, 66, 31, 20, 87, 69, 43], ⟨47, true, (143801/1000000)⟩⟩, ⟨.polynomial 41, [22, 60, 19, 73, 93, 3, 45], ⟨67, true, (53333/500000)⟩⟩, ⟨.polynomial 42, [9, 0, 88, 67, 21, 4, 52], ⟨678, true, (2418/15625)⟩⟩, ⟨.polynomial 24, [14, 44, 77], ⟨25, true, (202629/500000)⟩⟩, ⟨.polynomial 43, [94, 2, 69], ⟨37, true, (146333/500000)⟩⟩, ⟨.polynomial 28, [15, 77, 38], ⟨247, true, (16483/40000)⟩⟩]
def state29 : List Endpoint := [⟨247, true, (16483/40000)⟩, ⟨37, true, (146333/500000)⟩, ⟨25, true, (202629/500000)⟩, ⟨678, true, (2418/15625)⟩, ⟨67, true, (53333/500000)⟩, ⟨47, true, (143801/1000000)⟩, ⟨369, true, (93249/500000)⟩, ⟨569, true, (295933/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 44, [50, 80, 15], ⟨156, false, (138249/250000)⟩⟩, ⟨.polynomial 29, [31, 79, 9], ⟨256, false, (22813/100000)⟩⟩, ⟨.polynomial 29, [82, 80, 10], ⟨257, true, (6291/15625)⟩⟩, ⟨.polynomial 30, [83, 80, 10], ⟨259, true, (481933/1000000)⟩⟩, ⟨.polynomial 45, [82, 18, 7], ⟨278, true, (177361/500000)⟩⟩, ⟨.polynomial 46, [17, 13, 70], ⟨156, true, (204431/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [66, 22, 15, 23, 31, 90, 80], ⟨368, true, (69333/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [66, 21, 96, 24, 12, 7, 40], ⟨467, true, (49377/250000)⟩⟩]
def state30 : List Endpoint := [⟨467, true, (49377/250000)⟩, ⟨368, true, (69333/500000)⟩, ⟨156, true, (204431/500000)⟩, ⟨278, true, (177361/500000)⟩, ⟨259, true, (481933/1000000)⟩, ⟨257, true, (6291/15625)⟩, ⟨256, false, (22813/100000)⟩, ⟨156, false, (138249/250000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [63, 81, 44, 104, 102, 84, 78], ⟨456, true, (164497/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 2,3, true⟩, [63, 19, 97, 10, 70, 61], ⟨237, false, (268051/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,9, false⟩, [44, 72, 98, 14, 105, 16], ⟨379, true, (11021/62500)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [45, 73, 99, 15, 105, 2, 79], ⟨457, true, (134823/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [2, 83, 90, 98, 110, 38, 103], ⟨16, true, (13203/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,1, false⟩, [64, 80, 24, 13, 94, 83], ⟨157, true, (99249/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [65, 81, 25, 14, 10, 82, 80], ⟨579, true, (33699/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 0,9, false⟩, [65, 9, 30, 95, 73, 68, 105], ⟨69, false, (232157/500000)⟩⟩]
def state31 : List Endpoint := [⟨69, false, (232157/500000)⟩, ⟨579, true, (33699/250000)⟩, ⟨157, true, (99249/1000000)⟩, ⟨16, true, (13203/100000)⟩, ⟨457, true, (134823/1000000)⟩, ⟨379, true, (11021/62500)⟩, ⟨237, false, (268051/500000)⟩, ⟨456, true, (164497/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨69, false, (232157/500000)⟩, ⟨579, true, (33699/250000)⟩, ⟨157, true, (99249/1000000)⟩, ⟨16, true, (13203/100000)⟩, ⟨457, true, (134823/1000000)⟩, ⟨379, true, (11021/62500)⟩, ⟨467, true, (49377/250000)⟩, ⟨368, true, (69333/500000)⟩, ⟨156, true, (204431/500000)⟩, ⟨278, true, (177361/500000)⟩, ⟨259, true, (481933/1000000)⟩, ⟨257, true, (6291/15625)⟩, ⟨256, false, (22813/100000)⟩, ⟨156, false, (138249/250000)⟩, ⟨37, true, (146333/500000)⟩, ⟨25, true, (202629/500000)⟩, ⟨678, true, (2418/15625)⟩, ⟨369, true, (93249/500000)⟩, ⟨567, true, (13539/62500)⟩, ⟨127, true, (71301/500000)⟩, ⟨126, true, (144671/1000000)⟩, ⟨27, true, (2278/15625)⟩, ⟨257, false, (268877/500000)⟩, ⟨248, true, (54563/500000)⟩, ⟨148, true, (11643/62500)⟩, ⟨56, true, (217001/1000000)⟩, ⟨138, false, (150891418677/250000000000)⟩, ⟨135, false, (83777/100000)⟩, ⟨125, false, (197666620039/250000000000)⟩, ⟨124, false, (432703915653/500000000000)⟩, ⟨239, false, (711887/1000000)⟩, ⟨59, false, (154726503789/250000000000)⟩, ⟨39, false, (7921504937/10000000000)⟩, ⟨13, false, (7736554619/12500000000)⟩, ⟨35, false, (83777/100000)⟩, ⟨34, false, (38483016509/50000000000)⟩, ⟨29, false, (15058799651/31250000000)⟩, ⟨28, false, (45825850983/100000000000)⟩, ⟨24, false, (309126327961/500000000000)⟩, ⟨23, false, (18595200327/62500000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (37428440439/250000000000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (302071/500000)⟩, ⟨345, true, (16223/100000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨258, true, (132153690949/500000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (22073614051/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (247293/1000000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (116559042081/250000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (11516983491/50000000000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (10533671659/15625000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 22, 24, 27, 31, 45, 46, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(2,5,1), 6, 4,1, true⟩, [28, 8, 20, 58, 29, 48], ⟨146, false, (577877/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [29, 3, 20, 12, 24, 48, 25], ⟨478, true, (2227/15625)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 0,2, false⟩, [24, 20, 58, 60, 17, 23], ⟨26, true, (95299/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 2,1, true⟩, [25, 21, 59, 61, 62, 22], ⟨126, true, (144683/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 2,8, false⟩, [26, 22, 60, 62, 61, 13], ⟨268, true, (21411/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,5, true⟩, [4, 48, 11, 50, 66, 33, 17], ⟨257, false, (537367/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [19, 49, 24, 8, 21, 82, 3], ⟨27, true, (72963/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,1, true⟩, [20, 50, 25, 9, 66, 3], ⟨127, true, (3567/25000)⟩⟩]
def state32 : List Endpoint := [⟨127, true, (3567/25000)⟩, ⟨27, true, (72963/500000)⟩, ⟨257, false, (537367/1000000)⟩, ⟨268, true, (21411/200000)⟩, ⟨126, true, (144683/1000000)⟩, ⟨26, true, (95299/1000000)⟩, ⟨478, true, (2227/15625)⟩, ⟨146, false, (577877/1000000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 47, [5, 33, 66], ⟨25, true, (4053/10000)⟩⟩, ⟨.polynomial 32, [83, 12, 60], ⟨13, true, (31803/100000)⟩⟩, ⟨.polynomial 33, [84, 77, 17], ⟨38, true, (162333/500000)⟩⟩, ⟨.polynomial 34, [82, 80, 13], ⟨15, true, (285249/1000000)⟩⟩, ⟨.polynomial 35, [83, 78, 13], ⟨59, true, (80199/250000)⟩⟩, ⟨.polynomial 1, [41, 71, 9], ⟨156, false, (69123/125000)⟩⟩, ⟨.polynomial 48, [70, 9, 30], ⟨278, true, (354807/1000000)⟩⟩, ⟨.polynomial 36, [65, 20, 56], ⟨139, true, (11323/31250)⟩⟩]
def state33 : List Endpoint := [⟨139, true, (11323/31250)⟩, ⟨278, true, (354807/1000000)⟩, ⟨156, false, (69123/125000)⟩, ⟨59, true, (80199/250000)⟩, ⟨15, true, (285249/1000000)⟩, ⟨38, true, (162333/500000)⟩, ⟨13, true, (31803/100000)⟩, ⟨25, true, (4053/10000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 4, [30, 86, 5, 87, 50], ⟨78, true, (39783/200000)⟩⟩, ⟨.polynomial 5, [6, 4, 90, 87, 51], ⟨89, true, (102109/200000)⟩⟩, ⟨.polynomial 49, [9, 74, 11, 76, 12], ⟨26, true, (47699/500000)⟩⟩, ⟨.polynomial 6, [80, 15, 79, 77, 47], ⟨246, true, (61011/500000)⟩⟩, ⟨.polynomial 7, [79, 76, 78, 12, 14], ⟨126, true, (181/1250)⟩⟩, ⟨.polynomial 50, [79, 6, 78, 77, 15], ⟨268, true, (107147/1000000)⟩⟩, ⟨.polynomial 8, [97, 74, 11, 76, 57], ⟨358, true, (149893/1000000)⟩⟩, ⟨.polynomial 11, [82, 68, 15, 71, 52], ⟨157, true, (99263/1000000)⟩⟩]
def state34 : List Endpoint := [⟨157, true, (99263/1000000)⟩, ⟨358, true, (149893/1000000)⟩, ⟨268, true, (107147/1000000)⟩, ⟨126, true, (181/1250)⟩, ⟨246, true, (61011/500000)⟩, ⟨26, true, (47699/500000)⟩, ⟨89, true, (102109/200000)⟩, ⟨78, true, (39783/200000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 12, [83, 67, 3, 0, 10], ⟨127, true, (35677/250000)⟩⟩, ⟨.polynomial 39, [98, 65, 91, 42, 25], ⟨379, true, (176359/1000000)⟩⟩, ⟨.polynomial 16, [79, 93, 50, 100, 78, 29, 52], ⟨46, true, (17767/125000)⟩⟩, ⟨.polynomial 17, [85, 10, 83, 97, 38, 94, 64], ⟨567, true, (27087/125000)⟩⟩, ⟨.polynomial 18, [86, 10, 83, 98, 38, 95, 65], ⟨569, true, (148017/500000)⟩⟩, ⟨.polynomial 20, [80, 39, 71, 94, 13, 87, 57], ⟨369, true, (93283/500000)⟩⟩, ⟨.polynomial 40, [102, 80, 34, 20, 101, 83, 57], ⟨47, true, (28763/200000)⟩⟩, ⟨.polynomial 41, [22, 74, 19, 87, 107, 3, 59], ⟨67, true, (13339/125000)⟩⟩]
def state35 : List Endpoint := [⟨67, true, (13339/125000)⟩, ⟨47, true, (28763/200000)⟩, ⟨369, true, (93283/500000)⟩, ⟨569, true, (148017/500000)⟩, ⟨567, true, (27087/125000)⟩, ⟨46, true, (17767/125000)⟩, ⟨379, true, (176359/1000000)⟩, ⟨127, true, (35677/250000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨67, true, (13339/125000)⟩, ⟨47, true, (28763/200000)⟩, ⟨369, true, (93283/500000)⟩, ⟨569, true, (148017/500000)⟩, ⟨567, true, (27087/125000)⟩, ⟨46, true, (17767/125000)⟩, ⟨379, true, (176359/1000000)⟩, ⟨127, true, (35677/250000)⟩, ⟨157, true, (99263/1000000)⟩, ⟨358, true, (149893/1000000)⟩, ⟨268, true, (107147/1000000)⟩, ⟨126, true, (181/1250)⟩, ⟨246, true, (61011/500000)⟩, ⟨26, true, (47699/500000)⟩, ⟨38, true, (162333/500000)⟩, ⟨13, true, (31803/100000)⟩, ⟨27, true, (72963/500000)⟩, ⟨257, false, (537367/1000000)⟩, ⟨478, true, (2227/15625)⟩, ⟨69, false, (232157/500000)⟩, ⟨16, true, (13203/100000)⟩, ⟨467, true, (49377/250000)⟩, ⟨248, true, (54563/500000)⟩, ⟨148, true, (11643/62500)⟩, ⟨56, true, (217001/1000000)⟩, ⟨138, false, (150891418677/250000000000)⟩, ⟨135, false, (83777/100000)⟩, ⟨125, false, (197666620039/250000000000)⟩, ⟨124, false, (432703915653/500000000000)⟩, ⟨239, false, (711887/1000000)⟩, ⟨59, false, (154726503789/250000000000)⟩, ⟨39, false, (7921504937/10000000000)⟩, ⟨13, false, (7736554619/12500000000)⟩, ⟨35, false, (83777/100000)⟩, ⟨34, false, (38483016509/50000000000)⟩, ⟨29, false, (15058799651/31250000000)⟩, ⟨28, false, (45825850983/100000000000)⟩, ⟨24, false, (309126327961/500000000000)⟩, ⟨23, false, (18595200327/62500000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (37428440439/250000000000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (302071/500000)⟩, ⟨345, true, (16223/100000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨258, true, (132153690949/500000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (22073614051/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (247293/1000000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (116559042081/250000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (11516983491/50000000000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (10533671659/15625000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 21, 22, 25, 26, 30, 32, 35, 38, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 42, [9, 0, 69, 48, 14, 4, 33], ⟨678, true, (77413/500000)⟩⟩, ⟨.polynomial 24, [14, 25, 58], ⟨25, true, (405399/1000000)⟩⟩, ⟨.polynomial 43, [75, 2, 50], ⟨37, true, (36589/125000)⟩⟩, ⟨.polynomial 28, [15, 58, 24], ⟨247, true, (41253/100000)⟩⟩, ⟨.polynomial 44, [31, 61, 15], ⟨156, false, (552867/1000000)⟩⟩, ⟨.polynomial 29, [22, 60, 9], ⟨256, false, (227671/1000000)⟩⟩, ⟨.polynomial 29, [63, 61, 10], ⟨257, true, (50337/125000)⟩⟩, ⟨.polynomial 30, [64, 61, 10], ⟨259, true, (241017/500000)⟩⟩]
def state36 : List Endpoint := [⟨259, true, (241017/500000)⟩, ⟨257, true, (50337/125000)⟩, ⟨256, false, (227671/1000000)⟩, ⟨156, false, (552867/1000000)⟩, ⟨247, true, (41253/100000)⟩, ⟨37, true, (36589/125000)⟩, ⟨25, true, (405399/1000000)⟩, ⟨678, true, (77413/500000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 45, [63, 18, 7], ⟨278, true, (354973/1000000)⟩⟩, ⟨.polynomial 46, [17, 13, 51], ⟨156, true, (408959/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [47, 22, 15, 23, 24, 71, 61], ⟨368, true, (69361/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [47, 21, 77, 24, 12, 7, 29], ⟨467, true, (197623/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [44, 62, 32, 85, 83, 65, 59], ⟨456, true, (82249/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 2,3, true⟩, [44, 19, 78, 10, 51, 42], ⟨237, false, (536059/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,9, false⟩, [33, 53, 79, 14, 86, 16], ⟨379, true, (176373/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [34, 54, 80, 15, 86, 2, 60], ⟨457, true, (134829/1000000)⟩⟩]
def state37 : List Endpoint := [⟨457, true, (134829/1000000)⟩, ⟨379, true, (176373/1000000)⟩, ⟨237, false, (536059/1000000)⟩, ⟨456, true, (82249/500000)⟩, ⟨467, true, (197623/1000000)⟩, ⟨368, true, (69361/500000)⟩, ⟨156, true, (408959/1000000)⟩, ⟨278, true, (354973/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [2, 64, 71, 79, 91, 31, 84], ⟨16, true, (3301/25000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,1, false⟩, [45, 61, 24, 13, 75, 64], ⟨157, true, (24817/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [46, 62, 25, 14, 10, 63, 61], ⟨579, true, (134807/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 0,9, false⟩, [46, 9, 30, 76, 54, 49, 86], ⟨69, false, (464297/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,1, true⟩, [47, 10, 31, 77, 48, 67], ⟨146, false, (577711/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [48, 3, 28, 14, 43, 67, 44], ⟨478, true, (142537/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 0,2, false⟩, [39, 26, 77, 79, 20, 38], ⟨26, true, (19083/200000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 2,1, true⟩, [40, 27, 78, 80, 81, 30], ⟨126, true, (28961/200000)⟩⟩]
def state38 : List Endpoint := [⟨126, true, (28961/200000)⟩, ⟨26, true, (19083/200000)⟩, ⟨478, true, (142537/1000000)⟩, ⟨146, false, (577711/1000000)⟩, ⟨69, false, (464297/1000000)⟩, ⟨579, true, (134807/1000000)⟩, ⟨157, true, (24817/250000)⟩, ⟨16, true, (3301/25000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(2,5,7), 6, 2,8, false⟩, [41, 28, 79, 81, 80, 15], ⟨268, true, (13397/125000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,5, true⟩, [4, 67, 13, 69, 85, 52, 19], ⟨257, false, (26861/50000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [21, 68, 30, 8, 24, 101, 3], ⟨27, true, (145983/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,1, true⟩, [22, 69, 31, 9, 85, 3], ⟨127, true, (7137/50000)⟩⟩, ⟨.polynomial 47, [5, 52, 85], ⟨25, true, (50677/125000)⟩⟩, ⟨.polynomial 32, [102, 12, 79], ⟨13, true, (7951/25000)⟩⟩, ⟨.polynomial 33, [103, 96, 19], ⟨38, true, (162361/500000)⟩⟩, ⟨.polynomial 34, [101, 99, 13], ⟨15, true, (71317/250000)⟩⟩]
def state39 : List Endpoint := [⟨15, true, (71317/250000)⟩, ⟨38, true, (162361/500000)⟩, ⟨13, true, (7951/25000)⟩, ⟨25, true, (50677/125000)⟩, ⟨127, true, (7137/50000)⟩, ⟨27, true, (145983/1000000)⟩, ⟨257, false, (26861/50000)⟩, ⟨268, true, (13397/125000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨15, true, (71317/250000)⟩, ⟨38, true, (162361/500000)⟩, ⟨13, true, (7951/25000)⟩, ⟨25, true, (50677/125000)⟩, ⟨127, true, (7137/50000)⟩, ⟨27, true, (145983/1000000)⟩, ⟨257, false, (26861/50000)⟩, ⟨268, true, (13397/125000)⟩, ⟨126, true, (28961/200000)⟩, ⟨478, true, (142537/1000000)⟩, ⟨69, false, (464297/1000000)⟩, ⟨579, true, (134807/1000000)⟩, ⟨16, true, (3301/25000)⟩, ⟨457, true, (134829/1000000)⟩, ⟨379, true, (176373/1000000)⟩, ⟨456, true, (82249/500000)⟩, ⟨467, true, (197623/1000000)⟩, ⟨259, true, (241017/500000)⟩, ⟨257, true, (50337/125000)⟩, ⟨37, true, (36589/125000)⟩, ⟨678, true, (77413/500000)⟩, ⟨369, true, (93283/500000)⟩, ⟨248, true, (54563/500000)⟩, ⟨148, true, (11643/62500)⟩, ⟨56, true, (217001/1000000)⟩, ⟨138, false, (150891418677/250000000000)⟩, ⟨135, false, (83777/100000)⟩, ⟨125, false, (197666620039/250000000000)⟩, ⟨124, false, (432703915653/500000000000)⟩, ⟨239, false, (711887/1000000)⟩, ⟨59, false, (154726503789/250000000000)⟩, ⟨39, false, (7921504937/10000000000)⟩, ⟨35, false, (83777/100000)⟩, ⟨34, false, (38483016509/50000000000)⟩, ⟨29, false, (15058799651/31250000000)⟩, ⟨28, false, (45825850983/100000000000)⟩, ⟨24, false, (309126327961/500000000000)⟩, ⟨23, false, (18595200327/62500000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (37428440439/250000000000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (302071/500000)⟩, ⟨345, true, (16223/100000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨258, true, (132153690949/500000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (22073614051/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (247293/1000000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (116559042081/250000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (11516983491/50000000000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (10533671659/15625000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13, 15, 16, 17, 19, 20, 24, 25, 29, 31, 34, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 35, [69, 64, 11], ⟨59, true, (320807/1000000)⟩⟩, ⟨.polynomial 1, [28, 57, 9], ⟨156, false, (276431/500000)⟩⟩, ⟨.polynomial 48, [56, 9, 22], ⟨278, true, (177501/500000)⟩⟩, ⟨.polynomial 36, [51, 17, 42], ⟨139, true, (362373/1000000)⟩⟩, ⟨.polynomial 4, [23, 72, 5, 73, 36], ⟨78, true, (198947/1000000)⟩⟩, ⟨.polynomial 5, [6, 4, 76, 73, 37], ⟨89, true, (51057/100000)⟩⟩, ⟨.polynomial 49, [9, 60, 11, 62, 12], ⟨26, true, (47727/500000)⟩⟩, ⟨.polynomial 6, [66, 15, 65, 63, 34], ⟨246, true, (15257/125000)⟩⟩]
def state40 : List Endpoint := [⟨246, true, (15257/125000)⟩, ⟨26, true, (47727/500000)⟩, ⟨89, true, (51057/100000)⟩, ⟨78, true, (198947/1000000)⟩, ⟨139, true, (362373/1000000)⟩, ⟨278, true, (177501/500000)⟩, ⟨156, false, (276431/500000)⟩, ⟨59, true, (320807/1000000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 7, [65, 62, 64, 12, 14], ⟨126, true, (2897/20000)⟩⟩, ⟨.polynomial 50, [65, 6, 64, 63, 15], ⟨268, true, (10721/100000)⟩⟩, ⟨.polynomial 8, [83, 60, 11, 62, 43], ⟨358, true, (29981/200000)⟩⟩, ⟨.polynomial 11, [68, 54, 15, 57, 39], ⟨157, true, (99273/1000000)⟩⟩, ⟨.polynomial 12, [69, 53, 3, 0, 10], ⟨127, true, (142751/1000000)⟩⟩, ⟨.polynomial 39, [84, 51, 77, 34, 23], ⟨379, true, (176379/1000000)⟩⟩, ⟨.polynomial 16, [65, 79, 37, 86, 64, 26, 39], ⟨46, true, (71069/500000)⟩⟩, ⟨.polynomial 17, [71, 10, 69, 83, 33, 80, 50], ⟨567, true, (216717/1000000)⟩⟩]
def state41 : List Endpoint := [⟨567, true, (216717/1000000)⟩, ⟨46, true, (71069/500000)⟩, ⟨379, true, (176379/1000000)⟩, ⟨127, true, (142751/1000000)⟩, ⟨157, true, (99273/1000000)⟩, ⟨358, true, (29981/200000)⟩, ⟨268, true, (10721/100000)⟩, ⟨126, true, (2897/20000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 18, [72, 10, 69, 84, 33, 81, 51], ⟨569, true, (14803/50000)⟩⟩, ⟨.polynomial 20, [66, 34, 57, 80, 13, 73, 44], ⟨369, true, (93291/500000)⟩⟩, ⟨.polynomial 40, [88, 66, 31, 20, 87, 69, 44], ⟨47, true, (143819/1000000)⟩⟩, ⟨.polynomial 41, [22, 60, 19, 73, 93, 3, 46], ⟨67, true, (10673/100000)⟩⟩, ⟨.polynomial 42, [9, 0, 88, 67, 21, 4, 52], ⟨678, true, (77427/500000)⟩⟩, ⟨.polynomial 24, [14, 45, 77], ⟨25, true, (81091/200000)⟩⟩, ⟨.polynomial 43, [94, 2, 69], ⟨37, true, (29273/100000)⟩⟩, ⟨.polynomial 28, [15, 77, 39], ⟨247, true, (412679/1000000)⟩⟩]
def state42 : List Endpoint := [⟨247, true, (412679/1000000)⟩, ⟨37, true, (29273/100000)⟩, ⟨25, true, (81091/200000)⟩, ⟨678, true, (77427/500000)⟩, ⟨67, true, (10673/100000)⟩, ⟨47, true, (143819/1000000)⟩, ⟨369, true, (93291/500000)⟩, ⟨569, true, (14803/50000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 44, [51, 80, 15], ⟨156, false, (552817/1000000)⟩⟩, ⟨.polynomial 29, [31, 79, 9], ⟨256, false, (227503/1000000)⟩⟩, ⟨.polynomial 29, [82, 80, 10], ⟨257, true, (402717/1000000)⟩⟩, ⟨.polynomial 30, [83, 80, 10], ⟨259, true, (24103/50000)⟩⟩, ⟨.polynomial 45, [82, 18, 7], ⟨278, true, (44383/125000)⟩⟩, ⟨.polynomial 46, [17, 13, 70], ⟨156, true, (40899/100000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [66, 22, 15, 23, 31, 90, 80], ⟨368, true, (69373/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [66, 21, 96, 24, 12, 7, 40], ⟨467, true, (9883/50000)⟩⟩]
def state43 : List Endpoint := [⟨467, true, (9883/50000)⟩, ⟨368, true, (69373/500000)⟩, ⟨156, true, (40899/100000)⟩, ⟨278, true, (44383/125000)⟩, ⟨259, true, (24103/50000)⟩, ⟨257, true, (402717/1000000)⟩, ⟨256, false, (227503/1000000)⟩, ⟨156, false, (552817/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(0,3,9), 7, 2,3, true⟩, [63, 18, 96, 9, 69, 61], ⟨237, false, (536049/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,9, false⟩, [43, 71, 97, 13, 104, 15], ⟨379, true, (176383/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [44, 72, 98, 14, 104, 49, 78], ⟨457, true, (13483/100000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [2, 82, 89, 97, 109, 37, 102], ⟨16, true, (66021/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,1, false⟩, [64, 79, 23, 12, 93, 82], ⟨157, true, (3971/40000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [65, 80, 24, 13, 9, 81, 79], ⟨579, true, (134809/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,1, true⟩, [65, 8, 29, 94, 66, 84], ⟨146, false, (577647/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [66, 2, 26, 12, 61, 84, 62], ⟨478, true, (142539/1000000)⟩⟩]
def state44 : List Endpoint := [⟨478, true, (142539/1000000)⟩, ⟨146, false, (577647/1000000)⟩, ⟨579, true, (134809/1000000)⟩, ⟨157, true, (3971/40000)⟩, ⟨16, true, (66021/500000)⟩, ⟨457, true, (13483/100000)⟩, ⟨379, true, (176383/1000000)⟩, ⟨237, false, (536049/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨478, true, (142539/1000000)⟩, ⟨146, false, (577647/1000000)⟩, ⟨579, true, (134809/1000000)⟩, ⟨157, true, (3971/40000)⟩, ⟨16, true, (66021/500000)⟩, ⟨457, true, (13483/100000)⟩, ⟨379, true, (176383/1000000)⟩, ⟨467, true, (9883/50000)⟩, ⟨368, true, (69373/500000)⟩, ⟨278, true, (44383/125000)⟩, ⟨259, true, (24103/50000)⟩, ⟨257, true, (402717/1000000)⟩, ⟨256, false, (227503/1000000)⟩, ⟨156, false, (552817/1000000)⟩, ⟨37, true, (29273/100000)⟩, ⟨25, true, (81091/200000)⟩, ⟨678, true, (77427/500000)⟩, ⟨567, true, (216717/1000000)⟩, ⟨46, true, (71069/500000)⟩, ⟨127, true, (142751/1000000)⟩, ⟨27, true, (145983/1000000)⟩, ⟨257, false, (26861/50000)⟩, ⟨248, true, (54563/500000)⟩, ⟨148, true, (11643/62500)⟩, ⟨56, true, (217001/1000000)⟩, ⟨135, false, (83777/100000)⟩, ⟨125, false, (197666620039/250000000000)⟩, ⟨124, false, (432703915653/500000000000)⟩, ⟨59, false, (154726503789/250000000000)⟩, ⟨35, false, (83777/100000)⟩, ⟨34, false, (38483016509/50000000000)⟩, ⟨29, false, (15058799651/31250000000)⟩, ⟨28, false, (45825850983/100000000000)⟩, ⟨24, false, (309126327961/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (37428440439/250000000000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (302071/500000)⟩, ⟨345, true, (16223/100000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨258, true, (132153690949/500000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (22073614051/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (247293/1000000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (116559042081/250000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (11516983491/50000000000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (10533671659/15625000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15, 17, 18, 19, 24, 25, 27, 45, 46, 62, 63, 64, 66, 67, 68, 70, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(2,5,7), 6, 0,2, false⟩, [21, 17, 50, 52, 15, 20], ⟨26, true, (95461/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 2,1, true⟩, [22, 18, 51, 53, 54, 20], ⟨126, true, (36213/250000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 2,8, false⟩, [23, 19, 52, 54, 53, 11], ⟨268, true, (107221/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,5, true⟩, [4, 40, 10, 42, 58, 29, 15], ⟨257, false, (107433/200000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [17, 41, 21, 7, 19, 74, 3], ⟨27, true, (73003/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,1, true⟩, [18, 42, 22, 8, 58, 3], ⟨127, true, (142763/1000000)⟩⟩, ⟨.polynomial 47, [5, 30, 58], ⟨25, true, (202731/500000)⟩⟩, ⟨.polynomial 32, [75, 11, 52], ⟨13, true, (159021/500000)⟩⟩]
def state45 : List Endpoint := [⟨13, true, (159021/500000)⟩, ⟨25, true, (202731/500000)⟩, ⟨127, true, (142763/1000000)⟩, ⟨27, true, (73003/500000)⟩, ⟨257, false, (107433/200000)⟩, ⟨268, true, (107221/1000000)⟩, ⟨126, true, (36213/250000)⟩, ⟨26, true, (95461/1000000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 33, [76, 69, 16], ⟨38, true, (162373/500000)⟩⟩, ⟨.polynomial 34, [74, 72, 12], ⟨15, true, (11411/40000)⟩⟩, ⟨.polynomial 35, [75, 70, 12], ⟨59, true, (320809/1000000)⟩⟩, ⟨.polynomial 1, [37, 63, 9], ⟨156, false, (110563/200000)⟩⟩, ⟨.polynomial 48, [62, 9, 28], ⟨278, true, (14203/40000)⟩⟩, ⟨.polynomial 36, [57, 19, 48], ⟨139, true, (362383/1000000)⟩⟩, ⟨.polynomial 4, [28, 78, 5, 79, 43], ⟨78, true, (198959/1000000)⟩⟩, ⟨.polynomial 5, [6, 4, 82, 79, 44], ⟨89, true, (25529/50000)⟩⟩]
def state46 : List Endpoint := [⟨89, true, (25529/50000)⟩, ⟨78, true, (198959/1000000)⟩, ⟨139, true, (362383/1000000)⟩, ⟨278, true, (14203/40000)⟩, ⟨156, false, (110563/200000)⟩, ⟨59, true, (320809/1000000)⟩, ⟨15, true, (11411/40000)⟩, ⟨38, true, (162373/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 49, [9, 66, 11, 68, 12], ⟨26, true, (23869/250000)⟩⟩, ⟨.polynomial 6, [72, 15, 71, 69, 43], ⟨246, true, (122069/1000000)⟩⟩, ⟨.polynomial 7, [71, 68, 70, 12, 14], ⟨126, true, (144869/1000000)⟩⟩, ⟨.polynomial 50, [71, 6, 70, 69, 15], ⟨268, true, (53617/500000)⟩⟩, ⟨.polynomial 8, [89, 66, 11, 68, 50], ⟨358, true, (14991/100000)⟩⟩, ⟨.polynomial 11, [74, 60, 15, 63, 48], ⟨157, true, (99277/1000000)⟩⟩, ⟨.polynomial 12, [75, 59, 3, 0, 10], ⟨127, true, (142767/1000000)⟩⟩, ⟨.polynomial 17, [75, 8, 73, 87, 34, 84, 55], ⟨567, true, (54181/250000)⟩⟩]
def state47 : List Endpoint := [⟨567, true, (54181/250000)⟩, ⟨127, true, (142767/1000000)⟩, ⟨157, true, (99277/1000000)⟩, ⟨358, true, (14991/100000)⟩, ⟨268, true, (53617/500000)⟩, ⟨126, true, (144869/1000000)⟩, ⟨246, true, (122069/1000000)⟩, ⟨26, true, (23869/250000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 18, [76, 8, 73, 88, 34, 85, 56], ⟨569, true, (296067/1000000)⟩⟩, ⟨.polynomial 20, [70, 35, 61, 84, 11, 77, 51], ⟨369, true, (93293/500000)⟩⟩, ⟨.polynomial 40, [92, 70, 31, 18, 91, 73, 51], ⟨47, true, (7191/50000)⟩⟩, ⟨.polynomial 41, [20, 64, 17, 77, 97, 3, 53], ⟨67, true, (106737/1000000)⟩⟩, ⟨.polynomial 42, [7, 0, 92, 71, 19, 4, 57], ⟨678, true, (9679/62500)⟩⟩, ⟨.polynomial 24, [12, 53, 81], ⟨25, true, (405477/1000000)⟩⟩, ⟨.polynomial 43, [98, 2, 73], ⟨37, true, (292737/1000000)⟩⟩, ⟨.polynomial 28, [13, 81, 38], ⟨247, true, (412729/1000000)⟩⟩]
def state48 : List Endpoint := [⟨247, true, (412729/1000000)⟩, ⟨37, true, (292737/1000000)⟩, ⟨25, true, (405477/1000000)⟩, ⟨678, true, (9679/62500)⟩, ⟨67, true, (106737/1000000)⟩, ⟨47, true, (7191/50000)⟩, ⟨369, true, (93293/500000)⟩, ⟨569, true, (296067/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨247, true, (412729/1000000)⟩, ⟨37, true, (292737/1000000)⟩, ⟨25, true, (405477/1000000)⟩, ⟨678, true, (9679/62500)⟩, ⟨47, true, (7191/50000)⟩, ⟨369, true, (93293/500000)⟩, ⟨569, true, (296067/1000000)⟩, ⟨567, true, (54181/250000)⟩, ⟨127, true, (142767/1000000)⟩, ⟨157, true, (99277/1000000)⟩, ⟨268, true, (53617/500000)⟩, ⟨126, true, (144869/1000000)⟩, ⟨246, true, (122069/1000000)⟩, ⟨26, true, (23869/250000)⟩, ⟨38, true, (162373/500000)⟩, ⟨27, true, (73003/500000)⟩, ⟨257, false, (107433/200000)⟩, ⟨478, true, (142539/1000000)⟩, ⟨46, true, (71069/500000)⟩, ⟨248, true, (54563/500000)⟩, ⟨148, true, (11643/62500)⟩, ⟨56, true, (217001/1000000)⟩, ⟨125, false, (197666620039/250000000000)⟩, ⟨124, false, (432703915653/500000000000)⟩, ⟨59, false, (154726503789/250000000000)⟩, ⟨35, false, (83777/100000)⟩, ⟨34, false, (38483016509/50000000000)⟩, ⟨29, false, (15058799651/31250000000)⟩, ⟨28, false, (45825850983/100000000000)⟩, ⟨24, false, (309126327961/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (37428440439/250000000000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (16223/100000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨258, true, (132153690949/500000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (22073614051/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (247293/1000000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (116559042081/250000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (10533671659/15625000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 23, 27, 28, 32, 50, 54, 55, 56, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.polynomial 44, [22, 47, 11], ⟨156, false, (276399/500000)⟩⟩, ⟨.polynomial 29, [17, 46, 8], ⟨256, false, (227441/1000000)⟩⟩, ⟨.polynomial 29, [49, 47, 9], ⟨257, true, (100681/250000)⟩⟩, ⟨.polynomial 30, [50, 47, 9], ⟨259, true, (482067/1000000)⟩⟩, ⟨.polynomial 45, [49, 14, 7], ⟨278, true, (177549/500000)⟩⟩, ⟨.polynomial 46, [14, 12, 38], ⟨156, true, (409001/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [35, 18, 24, 19, 20, 57, 48], ⟨368, true, (34689/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [35, 17, 63, 20, 11, 7, 24], ⟨467, true, (197671/1000000)⟩⟩]
def state49 : List Endpoint := [⟨467, true, (197671/1000000)⟩, ⟨368, true, (34689/250000)⟩, ⟨156, true, (409001/1000000)⟩, ⟨278, true, (177549/500000)⟩, ⟨259, true, (482067/1000000)⟩, ⟨257, true, (100681/250000)⟩, ⟨256, false, (227441/1000000)⟩, ⟨156, false, (276399/500000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 5,1, false⟩, [31, 43, 16, 8, 56, 46], ⟨157, true, (49639/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [32, 44, 17, 9, 5, 45, 43], ⟨579, true, (13481/100000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 0,9, false⟩, [32, 4, 21, 57, 37, 34, 67], ⟨69, false, (46429/100000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 2,4, false⟩, [33, 5, 22, 58, 61, 60], ⟨246, true, (61037/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,1, true⟩, [34, 6, 23, 59, 35, 50], ⟨146, false, (577623/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [35, 4, 21, 10, 32, 50, 33], ⟨478, true, (7127/50000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 0,2, false⟩, [30, 21, 59, 61, 16, 29], ⟨26, true, (47739/500000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 2,1, true⟩, [31, 22, 60, 62, 63, 23], ⟨126, true, (14487/100000)⟩⟩]
def state50 : List Endpoint := [⟨126, true, (14487/100000)⟩, ⟨26, true, (47739/500000)⟩, ⟨478, true, (7127/50000)⟩, ⟨146, false, (577623/1000000)⟩, ⟨246, true, (61037/500000)⟩, ⟨69, false, (46429/100000)⟩, ⟨579, true, (13481/100000)⟩, ⟨157, true, (49639/500000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(2,5,7), 6, 2,8, false⟩, [32, 23, 61, 63, 62, 11], ⟨268, true, (53619/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,5, true⟩, [4, 50, 9, 52, 67, 39, 15], ⟨257, false, (107429/200000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [17, 51, 25, 9, 20, 82, 3], ⟨27, true, (73007/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,1, true⟩, [18, 52, 26, 10, 67, 3], ⟨127, true, (35693/250000)⟩⟩, ⟨.polynomial 47, [5, 41, 67], ⟨25, true, (405479/1000000)⟩⟩, ⟨.polynomial 33, [83, 77, 14], ⟨38, true, (81189/250000)⟩⟩, ⟨.polynomial 34, [82, 80, 13], ⟨15, true, (142639/500000)⟩⟩, ⟨.polynomial 35, [83, 78, 13], ⟨59, true, (32081/100000)⟩⟩]
def state51 : List Endpoint := [⟨59, true, (32081/100000)⟩, ⟨15, true, (142639/500000)⟩, ⟨38, true, (81189/250000)⟩, ⟨25, true, (405479/1000000)⟩, ⟨127, true, (35693/250000)⟩, ⟨27, true, (73007/500000)⟩, ⟨257, false, (107429/200000)⟩, ⟨268, true, (53619/500000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 51, [12, 69, 16], ⟨247, true, (82549/200000)⟩⟩, ⟨.polynomial 1, [47, 72, 9], ⟨156, false, (552797/1000000)⟩⟩, ⟨.polynomial 48, [71, 9, 29], ⟨278, true, (177551/500000)⟩⟩, ⟨.polynomial 4, [28, 86, 5, 87, 52], ⟨78, true, (49741/250000)⟩⟩, ⟨.polynomial 5, [6, 4, 89, 87, 53], ⟨89, true, (102117/200000)⟩⟩, ⟨.polynomial 49, [8, 74, 10, 76, 11], ⟨26, true, (23871/250000)⟩⟩, ⟨.polynomial 7, [78, 75, 77, 10, 12], ⟨126, true, (36219/250000)⟩⟩, ⟨.polynomial 50, [78, 4, 77, 76, 13], ⟨268, true, (107243/1000000)⟩⟩]
def state52 : List Endpoint := [⟨268, true, (107243/1000000)⟩, ⟨126, true, (36219/250000)⟩, ⟨26, true, (23871/250000)⟩, ⟨89, true, (102117/200000)⟩, ⟨78, true, (49741/250000)⟩, ⟨278, true, (177551/500000)⟩, ⟨156, false, (552797/1000000)⟩, ⟨247, true, (82549/200000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨268, true, (107243/1000000)⟩, ⟨126, true, (36219/250000)⟩, ⟨26, true, (23871/250000)⟩, ⟨89, true, (102117/200000)⟩, ⟨78, true, (49741/250000)⟩, ⟨156, false, (552797/1000000)⟩, ⟨247, true, (82549/200000)⟩, ⟨59, true, (32081/100000)⟩, ⟨15, true, (142639/500000)⟩, ⟨38, true, (81189/250000)⟩, ⟨25, true, (405479/1000000)⟩, ⟨127, true, (35693/250000)⟩, ⟨27, true, (73007/500000)⟩, ⟨257, false, (107429/200000)⟩, ⟨478, true, (7127/50000)⟩, ⟨246, true, (61037/500000)⟩, ⟨69, false, (46429/100000)⟩, ⟨579, true, (13481/100000)⟩, ⟨259, true, (482067/1000000)⟩, ⟨257, true, (100681/250000)⟩, ⟨47, true, (7191/50000)⟩, ⟨369, true, (93293/500000)⟩, ⟨46, true, (71069/500000)⟩, ⟨56, true, (217001/1000000)⟩, ⟨125, false, (197666620039/250000000000)⟩, ⟨124, false, (432703915653/500000000000)⟩, ⟨35, false, (83777/100000)⟩, ⟨34, false, (38483016509/50000000000)⟩, ⟨28, false, (45825850983/100000000000)⟩, ⟨24, false, (309126327961/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (37428440439/250000000000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (16223/100000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨258, true, (132153690949/500000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (22073614051/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (247293/1000000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (116559042081/250000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (10533671659/15625000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 18, 20, 21, 22, 28, 29, 36, 37, 50, 53, 54, 55, 57, 58, 60, 61, 62, 63, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.polynomial 8, [61, 41, 9, 42, 27], ⟨358, true, (18739/125000)⟩⟩, ⟨.polynomial 11, [48, 36, 12, 38, 26], ⟨157, true, (99279/1000000)⟩⟩, ⟨.polynomial 12, [49, 35, 3, 0, 7], ⟨127, true, (71387/500000)⟩⟩, ⟨.polynomial 39, [62, 33, 57, 24, 19], ⟨379, true, (88193/500000)⟩⟩, ⟨.polynomial 17, [50, 8, 48, 61, 23, 59, 32], ⟨567, true, (108363/500000)⟩⟩, ⟨.polynomial 18, [51, 8, 48, 62, 23, 60, 33], ⟨569, true, (29607/100000)⟩⟩, ⟨.polynomial 41, [16, 39, 14, 50, 68, 1, 30], ⟨67, true, (5337/50000)⟩⟩, ⟨.polynomial 42, [6, 0, 64, 45, 16, 2, 33], ⟨678, true, (154869/1000000)⟩⟩]
def state53 : List Endpoint := [⟨678, true, (154869/1000000)⟩, ⟨67, true, (5337/50000)⟩, ⟨569, true, (29607/100000)⟩, ⟨567, true, (108363/500000)⟩, ⟨379, true, (88193/500000)⟩, ⟨127, true, (71387/500000)⟩, ⟨157, true, (99279/1000000)⟩, ⟨358, true, (18739/125000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 24, [10, 31, 54], ⟨25, true, (81097/200000)⟩⟩, ⟨.polynomial 43, [69, 2, 47], ⟨37, true, (14637/50000)⟩⟩, ⟨.polynomial 27, [68, 66, 8], ⟨15, true, (285279/1000000)⟩⟩, ⟨.polynomial 44, [35, 57, 12], ⟨156, false, (552791/1000000)⟩⟩, ⟨.polynomial 29, [25, 56, 7], ⟨256, false, (227419/1000000)⟩⟩, ⟨.polynomial 29, [59, 57, 8], ⟨257, true, (201363/500000)⟩⟩, ⟨.polynomial 30, [60, 57, 8], ⟨259, true, (48207/100000)⟩⟩, ⟨.polynomial 45, [59, 15, 7], ⟨278, true, (44389/125000)⟩⟩]
def state54 : List Endpoint := [⟨278, true, (44389/125000)⟩, ⟨259, true, (48207/100000)⟩, ⟨257, true, (201363/500000)⟩, ⟨256, false, (227419/1000000)⟩, ⟨156, false, (552791/1000000)⟩, ⟨15, true, (285279/1000000)⟩, ⟨37, true, (14637/50000)⟩, ⟨25, true, (81097/200000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 52, [55, 12, 47], ⟨139, true, (181193/500000)⟩⟩, ⟨.polynomial 46, [15, 12, 50], ⟨156, true, (81801/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [47, 33, 40, 20, 27, 68, 59], ⟨368, true, (3469/25000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [47, 19, 74, 21, 39, 25, 33], ⟨467, true, (7907/40000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,1, true⟩, [44, 2, 21, 66, 45, 57], ⟨146, false, (288807/500000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 0,2, false⟩, [34, 16, 65, 67, 12, 33], ⟨26, true, (19097/200000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 2,1, true⟩, [35, 17, 66, 68, 69, 19], ⟨126, true, (144877/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 2,8, false⟩, [36, 18, 67, 69, 68, 7], ⟨268, true, (26811/250000)⟩⟩]
def state55 : List Endpoint := [⟨268, true, (26811/250000)⟩, ⟨126, true, (144877/1000000)⟩, ⟨26, true, (19097/200000)⟩, ⟨146, false, (288807/500000)⟩, ⟨467, true, (7907/40000)⟩, ⟨368, true, (3469/25000)⟩, ⟨156, true, (81801/200000)⟩, ⟨139, true, (181193/500000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨268, true, (26811/250000)⟩, ⟨126, true, (144877/1000000)⟩, ⟨26, true, (19097/200000)⟩, ⟨146, false, (288807/500000)⟩, ⟨467, true, (7907/40000)⟩, ⟨368, true, (3469/25000)⟩, ⟨139, true, (181193/500000)⟩, ⟨259, true, (48207/100000)⟩, ⟨257, true, (201363/500000)⟩, ⟨256, false, (227419/1000000)⟩, ⟨156, false, (552791/1000000)⟩, ⟨15, true, (285279/1000000)⟩, ⟨37, true, (14637/50000)⟩, ⟨25, true, (81097/200000)⟩, ⟨678, true, (154869/1000000)⟩, ⟨567, true, (108363/500000)⟩, ⟨157, true, (99279/1000000)⟩, ⟨59, true, (32081/100000)⟩, ⟨579, true, (13481/100000)⟩, ⟨56, true, (217001/1000000)⟩, ⟨125, false, (197666620039/250000000000)⟩, ⟨35, false, (83777/100000)⟩, ⟨28, false, (45825850983/100000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨258, true, (132153690949/500000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (22073614051/100000000000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (247293/1000000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨58, true, (116559042081/250000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 5, 7, 9, 10, 11, 12, 13, 14, 15, 16, 19, 22, 31, 41, 47, 48, 50, 52, 54, 55, 56, 57, 58, 59, 60, 62, 64, 65, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 81, 82, 83, 84, 86, 87] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 2,5, true⟩, [3, 26, 4, 28, 39, 20, 9], ⟨257, false, (537137/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [11, 27, 16, 17, 14, 50, 3], ⟨27, true, (146017/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,1, true⟩, [12, 28, 17, 18, 39, 3], ⟨127, true, (5711/40000)⟩⟩, ⟨.polynomial 47, [5, 22, 39], ⟨25, true, (202743/500000)⟩⟩, ⟨.polynomial 33, [52, 48, 9], ⟨38, true, (8119/25000)⟩⟩, ⟨.polynomial 48, [39, 5, 19], ⟨278, true, (355113/1000000)⟩⟩, ⟨.polynomial 4, [18, 51, 1, 52, 27], ⟨78, true, (198967/1000000)⟩⟩, ⟨.polynomial 49, [3, 41, 5, 43, 6], ⟨26, true, (95487/1000000)⟩⟩]
def state56 : List Endpoint := [⟨26, true, (95487/1000000)⟩, ⟨78, true, (198967/1000000)⟩, ⟨278, true, (355113/1000000)⟩, ⟨38, true, (8119/25000)⟩, ⟨25, true, (202743/500000)⟩, ⟨127, true, (5711/40000)⟩, ⟨27, true, (146017/1000000)⟩, ⟨257, false, (537137/1000000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 6, [47, 9, 46, 44, 28], ⟨246, true, (30519/250000)⟩⟩, ⟨.polynomial 7, [46, 43, 45, 6, 8], ⟨126, true, (144879/1000000)⟩⟩, ⟨.polynomial 50, [46, 4, 45, 44, 9], ⟨268, true, (53623/500000)⟩⟩, ⟨.polynomial 17, [47, 4, 45, 56, 19, 55, 33], ⟨567, true, (216727/1000000)⟩⟩, ⟨.polynomial 20, [43, 19, 37, 54, 18, 48, 32], ⟨369, true, (46647/250000)⟩⟩, ⟨.polynomial 41, [9, 39, 24, 47, 62, 1, 33], ⟨67, true, (106741/1000000)⟩⟩, ⟨.polynomial 53, [6, 58, 3], ⟨28, true, (295733/1000000)⟩⟩, ⟨.polynomial 43, [63, 1, 45], ⟨37, true, (292741/1000000)⟩⟩]
def state57 : List Endpoint := [⟨37, true, (292741/1000000)⟩, ⟨28, true, (295733/1000000)⟩, ⟨67, true, (106741/1000000)⟩, ⟨369, true, (46647/250000)⟩, ⟨567, true, (216727/1000000)⟩, ⟨268, true, (53623/500000)⟩, ⟨126, true, (144879/1000000)⟩, ⟨246, true, (30519/250000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨37, true, (292741/1000000)⟩, ⟨28, true, (295733/1000000)⟩, ⟨369, true, (46647/250000)⟩, ⟨567, true, (216727/1000000)⟩, ⟨126, true, (144879/1000000)⟩, ⟨246, true, (30519/250000)⟩, ⟨26, true, (95487/1000000)⟩, ⟨38, true, (8119/25000)⟩, ⟨259, true, (48207/100000)⟩, ⟨157, true, (99279/1000000)⟩, ⟨59, true, (32081/100000)⟩, ⟨579, true, (13481/100000)⟩, ⟨125, false, (197666620039/250000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 3, 4, 6, 7, 8, 11, 23, 32, 33, 34, 36, 39, 40, 41, 42, 43, 44, 45, 47, 48, 49, 50, 52, 53, 56, 57, 59, 60, 63, 64, 66] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.polynomial 54, [27, 4, 20], ⟨123, true, (330879/1000000)⟩⟩, ⟨.polynomial 55, [28, 23, 3], ⟨239, true, (93147/250000)⟩⟩, ⟨.polynomial 44, [14, 26, 6], ⟨156, false, (138197/250000)⟩⟩, ⟨.polynomial 29, [27, 26, 6], ⟨257, true, (402727/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,1, true⟩, [1, 20, 7, 13, 29, 8], ⟨127, true, (142777/1000000)⟩⟩]
def state58 : List Endpoint := [⟨127, true, (142777/1000000)⟩, ⟨257, true, (402727/1000000)⟩, ⟨156, false, (138197/250000)⟩, ⟨239, true, (93147/250000)⟩, ⟨123, true, (330879/1000000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-8119/25000),[])]
def factor2 : Polynomial := [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12]), ((-347/500),[])]
def factor3 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-32081/100000),[])]
def factor4 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-93147/250000),[])]
def factor5 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-330879/1000000),[])]
def factor6 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-48207/100000),[])]
def factor7 : Polynomial := [(1,[4, 5]), (-1,[1, 5]), (1,[1]), ((-347/500),[])]
def factor8 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[6, 13]), (1,[2, 13]), (1,[7, 12]), (-1,[2, 7]), ((-46647/250000),[])]
def factor12 : Polynomial := [(-1,[8, 13]), (1,[7, 8]), (1,[6, 13]), (1,[9, 12]), (-1,[6, 9]), (-1,[7, 12]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[8, 13]), (-1,[0, 8]), (-1,[9, 12]), (1,[0, 12]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8]), ((-292741/1000000),[])]
def factor19 : Polynomial := [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1]), ((-402727/1000000),[])]
def factor20 : Polynomial := [(1,[5]),(-1,[3])]
def factor21 : Polynomial := [(1,[2]),(-1,[4])]
def factor22 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation27
def rel : Relation := Relation.quad (0,2,3,7) [6] false
end CoordinateRelation27
def factor27 : Polynomial := [(-1,[0, 1]), (1,[2, 9]), (1,[0, 8]), ((-449/1000),[])]
namespace CoordinateRelation28
def rel : Relation := Relation.quad (0,2,6,9) [7] false
end CoordinateRelation28
def factor28 : Polynomial := [(1,[1, 7]), (-1,[0, 1]), (1,[6, 13]), (-1,[7, 12]), (1,[0, 12]), ((-449/1000),[])]
namespace CoordinateRelation29
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
end CoordinateRelation29
def factor29 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), (-1,[2, 3]), (1,[1, 3])]
def factor30 : Polynomial := [(1,[6, 13]), (-1,[5, 6]), (-1,[7, 12]), (1,[5, 12]), ((-279/1000),[])]
def factor31 : Polynomial := [(1,[7]), (-1,[1, 7]), (-1,[3, 6]), (1,[1, 3]), ((-30519/250000),[])]
def factor32 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-93/1000),[])]
namespace CoordinateRelation33
def rel : Relation := Relation.quad (0,2,3,8) [6] false
end CoordinateRelation33
def factor33 : Polynomial := [(-1,[0, 1]), (1,[2, 11]), (1,[0, 10]), ((-449/1000),[])]
namespace CoordinateRelation34
def rel : Relation := Relation.quad (2,3,9,1) [6, 7] false
end CoordinateRelation34
def factor34 : Polynomial := [(1,[2, 13]), (1,[5, 12]), (-1,[1, 5]), ((-93/125),[])]
namespace CoordinateRelation35
def rel : Relation := Relation.quad (2,6,9,1) [7] false
end CoordinateRelation35
def factor35 : Polynomial := [(1,[5, 12]), (-1,[1, 5]), (1,[6, 13]), (-1,[7, 12]), (1,[1, 7]), ((-449/1000),[])]
def factor36 : Polynomial := [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10]), ((-295733/1000000),[])]
def factor37 : Polynomial := [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), ((907/1000),[]), (1,[3, 10])]
def factor38 : Polynomial := [(1,[1, 7]), (-1,[0, 1]), (1,[0, 6]), ((-95487/1000000),[])]
def factor39 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor40 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-279/1000),[])]
def factor41 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-13481/100000),[])]
def factor42 : Polynomial := [(1,[8, 13]), (-1,[5, 8]), (-1,[9, 12]), (1,[5, 12]), ((-93/1000),[])]
def factor43 : Polynomial := [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5]), ((-142777/1000000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42, factor43]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state58, e.Holds (areaVars W)) :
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
  · have he := hb (⟨38, true, (8119/25000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((8119/25000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨39, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (32081/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((32081/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (93147/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((93147/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (330879/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((330879/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (48207/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((48207/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨125, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,1)) at he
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
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨369, true, (46647/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,9) false hs (by decide) (by decide +kernel)
    change (((46647/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨679, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨36, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨79, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,9)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨256, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨37, true, (292741/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,7) true hs (by decide) (by decide +kernel)
    change (((292741/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (402727/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) true hs (by decide) (by decide +kernel)
    change (((402727/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,7) [6] false (by decide +kernel)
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
  · have hr := quad_cost_clause p.domain hs (0,2,6,9) [7] false (by decide +kernel)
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
  · have hr := signed_clause hs CoordinateRelation29.terms (by simpa [CoordinateRelation29.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation29.terms) hs (by decide +kernel) hr
    unfold factor29
    norm_num [CoordinateRelation29.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨169, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,9) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,9)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (30519/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)
    change (((30519/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,8) [6] false (by decide +kernel)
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
  · have hr := quad_cost_clause p.domain hs (2,3,9,1) [6, 7] false (by decide +kernel)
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
  · have hr := quad_cost_clause p.domain hs (2,6,9,1) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation35.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation35.rel.index facts true).getD [] = (CoordinateRelation35.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation35.rel.terms) hs (by decide +kernel) hr
    unfold factor35
    norm_num [CoordinateRelation35.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨28, true, (295733/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)
    change (((295733/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,8)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨458, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,8)) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨26, true, (95487/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,6) true hs (by decide) (by decide +kernel)
    change (((95487/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,6)) at he
    rw [← hsg] at he
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (13481/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((13481/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor41
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨179, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,9)) at he
    rw [← hsg] at he
    unfold factor42
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨127, true, (142777/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,7) false hs (by decide) (by decide +kernel)
    change (((142777/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,7)) at he
    rw [← hsg] at he
    unfold factor43
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((9967/50000),(139009/500000)), ((83109/250000),(381439/1000000)), ((780053/1000000),(811941/1000000)), ((755401/1000000),(103387/125000)), ((78143/100000),(818607/1000000)), ((175337/250000),(164179/200000)), ((438167/1000000),(231007/500000)), ((200451/1000000),(243347/1000000)), ((254791/1000000),(145169/500000)), ((11637/20000),(667579/1000000)), ((490467/500000),1), ((83143/250000),(404267/1000000)), ((1871/6250),(172513/500000)), ((47723/50000),1)]

def box0 : Box := [((65319/500000),(3293/8000)), ((125883/1000000),(228591/500000)), ((9061/12500),(83777/100000)), ((302071/500000),(83777/100000)), ((302071/500000),(83777/100000)), ((302071/500000),(217347/250000)), ((175921/500000),(14673/25000)), ((149999/1000000),(374537/1000000)), ((145577/1000000),(448469/1000000)), ((100581/250000),(772609/1000000)), ((922641/1000000),1), ((57863/200000),(251223/500000)), ((125883/1000000),(468753/1000000)), ((882853/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(65319/500000)⟩, ⟨1,11,true,(57863/200000)⟩, ⟨2,0,false,(3293/8000)⟩, ⟨2,2,true,(9061/12500)⟩, ⟨2,13,true,(882853/1000000)⟩, ⟨3,12,false,(468753/1000000)⟩, ⟨4,1,false,(232591/500000)⟩, ⟨5,1,false,(228591/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmppmppp.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((65319/500000),(3293/8000)), ((125883/1000000),(228591/500000)), ((9061/12500),(830433/1000000)), ((627349/1000000),(83777/100000)), ((364789/500000),(83777/100000)), ((311121/500000),(217347/250000)), ((175921/500000),(14673/25000)), ((149999/1000000),(374537/1000000)), ((145577/1000000),(448469/1000000)), ((100581/250000),(772609/1000000)), ((465449/500000),1), ((57863/200000),(62467/125000)), ((125883/1000000),(3557/10000)), ((882853/1000000),1)]
def cutGroup1 : List Cut := [⟨6,4,true,(607953/1000000)⟩, ⟨6,12,false,(3557/10000)⟩, ⟨7,4,true,(364789/500000)⟩, ⟨7,5,true,(311121/500000)⟩, ⟨8,2,false,(830433/1000000)⟩, ⟨8,3,true,(627349/1000000)⟩, ⟨8,10,true,(465449/500000)⟩, ⟨8,11,false,(62467/125000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((65319/500000),(3293/8000)), ((125883/1000000),(228591/500000)), ((9061/12500),(830433/1000000)), ((627349/1000000),(83777/100000)), ((364789/500000),(83777/100000)), ((311121/500000),(434681/500000)), ((175921/500000),(143159/250000)), ((4767/31250),(369081/1000000)), ((73157/500000),(414309/1000000)), ((100581/250000),(771763/1000000)), ((465449/500000),1), ((57863/200000),(62467/125000)), ((125883/1000000),(3557/10000)), ((882853/1000000),1)]
def cutGroup2 : List Cut := [⟨9,5,false,(434681/500000)⟩, ⟨10,6,false,(36261/62500)⟩, ⟨11,6,false,(143159/250000)⟩, ⟨12,8,false,(414309/1000000)⟩, ⟨13,9,false,(771763/1000000)⟩, ⟨14,7,true,(4767/31250)⟩, ⟨15,7,false,(369081/1000000)⟩, ⟨16,8,true,(73157/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((37777/250000),(3293/8000)), ((214983/1000000),(228591/500000)), ((364789/500000),(830433/1000000)), ((627349/1000000),(83777/100000)), ((364789/500000),(830433/1000000)), ((627349/1000000),(434681/500000)), ((175921/500000),(10093/20000)), ((4767/31250),(369081/1000000)), ((73157/500000),(348179/1000000)), ((417977/1000000),(771763/1000000)), ((465449/500000),1), ((57863/200000),(62467/125000)), ((125883/1000000),(3557/10000)), ((882853/1000000),1)]
def cutGroup3 : List Cut := [⟨17,1,true,(214983/1000000)⟩, ⟨17,6,false,(10093/20000)⟩, ⟨18,9,true,(417977/1000000)⟩, ⟨19,8,false,(348179/1000000)⟩, ⟨20,5,true,(627349/1000000)⟩, ⟨21,2,true,(364789/500000)⟩, ⟨21,4,false,(830433/1000000)⟩, ⟨22,0,true,(37777/250000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((37777/250000),(3293/8000)), ((214983/1000000),(228591/500000)), ((364789/500000),(830433/1000000)), ((633221/1000000),(830433/1000000)), ((364789/500000),(830433/1000000)), ((633221/1000000),(868001/1000000)), ((377623/1000000),(10093/20000)), ((4767/31250),(369081/1000000)), ((73157/500000),(348179/1000000)), ((474659/1000000),(771763/1000000)), ((465449/500000),1), ((57863/200000),(61733/125000)), ((64863/500000),(3557/10000)), ((882853/1000000),1)]
def cutGroup4 : List Cut := [⟨23,3,true,(633221/1000000)⟩, ⟨23,11,false,(61733/125000)⟩, ⟨24,5,false,(868001/1000000)⟩, ⟨25,12,true,(64863/500000)⟩, ⟨26,3,false,(830433/1000000)⟩, ⟨27,9,true,(474659/1000000)⟩, ⟨28,6,true,(377623/1000000)⟩, ⟨29,5,true,(633221/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((37777/250000),(287389/1000000)), ((214983/1000000),(449237/1000000)), ((754219/1000000),(830433/1000000)), ((633221/1000000),(830433/1000000)), ((731221/1000000),(830433/1000000)), ((160523/250000),(868001/1000000)), ((377623/1000000),(10093/20000)), ((4767/31250),(369081/1000000)), ((73157/500000),(348179/1000000)), ((474659/1000000),(771763/1000000)), ((465449/500000),1), ((292563/1000000),(61733/125000)), ((64863/500000),(348363/1000000)), ((230523/250000),1)]
def cutGroup5 : List Cut := [⟨1,11,true,(292563/1000000)⟩, ⟨2,0,false,(287389/1000000)⟩, ⟨2,2,true,(754219/1000000)⟩, ⟨2,13,true,(230523/250000)⟩, ⟨5,1,false,(449237/1000000)⟩, ⟨6,12,false,(348363/1000000)⟩, ⟨7,4,true,(731221/1000000)⟩, ⟨7,5,true,(160523/250000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((37777/250000),(287389/1000000)), ((214983/1000000),(449237/1000000)), ((754219/1000000),(103387/125000)), ((167737/250000),(830433/1000000)), ((731221/1000000),(830433/1000000)), ((160523/250000),(867277/1000000)), ((377623/1000000),(10093/20000)), ((4767/31250),(89717/250000)), ((73157/500000),(348179/1000000)), ((474659/1000000),(771763/1000000)), ((952797/1000000),1), ((292563/1000000),(28253/62500)), ((50241/250000),(348363/1000000)), ((230523/250000),1)]
def cutGroup6 : List Cut := [⟨8,2,false,(103387/125000)⟩, ⟨8,3,true,(167737/250000)⟩, ⟨8,10,true,(952797/1000000)⟩, ⟨8,11,false,(28253/62500)⟩, ⟨9,5,false,(867277/1000000)⟩, ⟨30,7,false,(359681/1000000)⟩, ⟨30,12,true,(50241/250000)⟩, ⟨10,7,false,(89717/250000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((37777/250000),(287389/1000000)), ((83109/250000),(449237/1000000)), ((754219/1000000),(103387/125000)), ((167737/250000),(830433/1000000)), ((731221/1000000),(830433/1000000)), ((160523/250000),(867277/1000000)), ((377623/1000000),(15471/31250)), ((171351/1000000),(55497/200000)), ((91659/500000),(167753/500000)), ((474659/1000000),(768887/1000000)), ((952797/1000000),1), ((292563/1000000),(28253/62500)), ((50241/250000),(348363/1000000)), ((230523/250000),1)]
def cutGroup7 : List Cut := [⟨12,8,false,(167753/500000)⟩, ⟨13,9,false,(768887/1000000)⟩, ⟨14,7,true,(171351/1000000)⟩, ⟨15,7,false,(55497/200000)⟩, ⟨16,8,true,(91659/500000)⟩, ⟨31,1,true,(248959/1000000)⟩, ⟨31,6,false,(15471/31250)⟩, ⟨17,1,true,(83109/250000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((188007/1000000),(287389/1000000)), ((83109/250000),(86711/200000)), ((754219/1000000),(103387/125000)), ((167737/250000),(103387/125000)), ((731221/1000000),(103387/125000)), ((167737/250000),(85147/100000)), ((194477/500000),(231007/500000)), ((171351/1000000),(55497/200000)), ((91659/500000),(167753/500000)), ((474659/1000000),(768887/1000000)), ((952797/1000000),1), ((292563/1000000),(28253/62500)), ((50241/250000),(348363/1000000)), ((230523/250000),1)]
def cutGroup8 : List Cut := [⟨17,6,false,(231007/500000)⟩, ⟨32,1,false,(86711/200000)⟩, ⟨32,6,true,(194477/500000)⟩, ⟨20,5,true,(167737/250000)⟩, ⟨21,4,false,(103387/125000)⟩, ⟨22,0,true,(188007/1000000)⟩, ⟨24,5,false,(85147/100000)⟩, ⟨26,3,false,(103387/125000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((188007/1000000),(287389/1000000)), ((83109/250000),(381439/1000000)), ((754219/1000000),(103387/125000)), ((167737/250000),(103387/125000)), ((731221/1000000),(103387/125000)), ((167737/250000),(85147/100000)), ((438167/1000000),(231007/500000)), ((171351/1000000),(55497/200000)), ((91659/500000),(167753/500000)), ((135449/250000),(768887/1000000)), ((952797/1000000),1), ((155453/500000),(28253/62500)), ((1871/6250),(348363/1000000)), ((463393/500000),1)]
def cutGroup9 : List Cut := [⟨27,9,true,(135449/250000)⟩, ⟨33,11,true,(155453/500000)⟩, ⟨28,6,true,(107047/250000)⟩, ⟨28,13,true,(463393/500000)⟩, ⟨34,12,true,(208587/1000000)⟩, ⟨35,1,false,(381439/1000000)⟩, ⟨35,6,true,(438167/1000000)⟩, ⟨35,12,true,(1871/6250)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((9967/50000),(139009/500000)), ((83109/250000),(381439/1000000)), ((780053/1000000),(103387/125000)), ((167737/250000),(103387/125000)), ((78143/100000),(103387/125000)), ((167737/250000),(85147/100000)), ((438167/1000000),(231007/500000)), ((171351/1000000),(55497/200000)), ((91659/500000),(167753/500000)), ((135449/250000),(768887/1000000)), ((952797/1000000),1), ((83143/250000),(28253/62500)), ((1871/6250),(172513/500000)), ((47723/50000),1)]
def cutGroup10 : List Cut := [⟨35,13,true,(474193/500000)⟩, ⟨36,0,true,(9967/50000)⟩, ⟨1,11,true,(83143/250000)⟩, ⟨2,0,false,(139009/500000)⟩, ⟨2,2,true,(780053/1000000)⟩, ⟨2,13,true,(47723/50000)⟩, ⟨6,4,true,(78143/100000)⟩, ⟨6,12,false,(172513/500000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((9967/50000),(139009/500000)), ((83109/250000),(381439/1000000)), ((780053/1000000),(811941/1000000)), ((755401/1000000),(103387/125000)), ((78143/100000),(818607/1000000)), ((175337/250000),(164179/200000)), ((438167/1000000),(231007/500000)), ((178867/1000000),(55497/200000)), ((91659/500000),(167753/500000)), ((135449/250000),(768887/1000000)), ((490467/500000),1), ((83143/250000),(404267/1000000)), ((1871/6250),(172513/500000)), ((47723/50000),1)]
def cutGroup11 : List Cut := [⟨7,5,true,(175337/250000)⟩, ⟨8,2,false,(811941/1000000)⟩, ⟨8,3,true,(755401/1000000)⟩, ⟨8,10,true,(490467/500000)⟩, ⟨8,11,false,(404267/1000000)⟩, ⟨37,4,false,(818607/1000000)⟩, ⟨9,5,false,(164179/200000)⟩, ⟨38,7,true,(178867/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def box12 : Box := [((9967/50000),(139009/500000)), ((83109/250000),(381439/1000000)), ((780053/1000000),(811941/1000000)), ((755401/1000000),(103387/125000)), ((78143/100000),(818607/1000000)), ((175337/250000),(164179/200000)), ((438167/1000000),(231007/500000)), ((200451/1000000),(65839/250000)), ((5951/31250),(145169/500000)), ((11637/20000),(362757/500000)), ((490467/500000),1), ((83143/250000),(404267/1000000)), ((1871/6250),(172513/500000)), ((47723/50000),1)]
def cutGroup12 : List Cut := [⟨39,7,true,(3879/20000)⟩, ⟨10,7,false,(65839/250000)⟩, ⟨40,9,true,(11637/20000)⟩, ⟨41,9,false,(5923/8000)⟩, ⟨42,9,false,(362757/500000)⟩, ⟨43,8,true,(5951/31250)⟩, ⟨12,8,false,(145169/500000)⟩, ⟨14,7,true,(200451/1000000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some box12 := by
  decide +kernel

def cutGroup13 : List Cut := [⟨15,7,false,(243347/1000000)⟩, ⟨16,8,true,(254791/1000000)⟩, ⟨16,9,false,(667579/1000000)⟩]
theorem cutCheck13 : refineBox coordinateFactors box12 cutGroup13 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppmppp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state58, e.Holds (areaVars W)) :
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

theorem coordinate_false (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppmppp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state58, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor31.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor31 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hbox : BoundsRpmppmppp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6))) : False := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hAQS hBEP hBFP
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
  have hkept36 := retain_endpoints hstate35 retainChecked36
  have hstate36 := replayWithCorners_sound hs hx hr hkept36 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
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
  have hkept53 := retain_endpoints hstate52 retainChecked53
  have hstate53 := replayWithCorners_sound hs hx hr hkept53 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hkept56 := retain_endpoints hstate55 retainChecked56
  have hstate56 := replayWithCorners_sound hs hx hr hkept56 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hkept58 := retain_endpoints hstate57 retainChecked58
  have hstate58 := replayWithCorners_sound hs hx hr hkept58 checked58
  exact coordinate_false p hbox hs hstate58


end Stage0

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6))) : False := by
  have hbox := BoundsRpmppmppp.bounds_hold p hc  hEHQ hAFP hAFQ hACP hAEP hAPR hAQS hBEP
  exact Stage0.excluded p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hAQS hBEP hBFP

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_SH.Rpmppmpppp
