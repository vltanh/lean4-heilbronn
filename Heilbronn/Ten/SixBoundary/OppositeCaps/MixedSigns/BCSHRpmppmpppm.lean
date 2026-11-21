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

/-! The scalar contradiction of the BC/SH route Rpmppmpppm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_SH.Rpmppmpppm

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

def facts : List SFact := [Bracket.fact (6,9,2) true, Bracket.fact (6,8,2) false, Bracket.fact (7,4,0) false, Bracket.fact (7,8,9) true, Bracket.fact (2,7,5) false, Bracket.fact (6,8,9) true, Bracket.fact (1,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,5,7) true, Bracket.fact (3,5,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) true, Bracket.fact (0,7,9) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false] ++ base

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
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) true :: Bracket.fact (0,7,9) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb19 := (Bracket.fact (6,9,2) true) :: (Bracket.fact (6,8,2) false) :: (Bracket.fact (7,4,0) false) :: (Bracket.fact (7,8,9) true) :: (Bracket.fact (2,7,5) false) :: tb14
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .hull 5, .central true, .hull 4, false, true⟩, ⟨0, .central true, .hull 4, .hull 5, false, false⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨1, .hull 5, .central false, .hull 4, false, true⟩]) ht14 (by rfl)
  exact ht19

def seeds : List Endpoint := [⟨139, false, (12535166059/20000000000)⟩, ⟨138, false, (150891418677/250000000000)⟩, ⟨135, false, (83777/100000)⟩, ⟨345, false, (9408608167/25000000000)⟩, ⟨125, false, (197666620039/250000000000)⟩, ⟨124, false, (432703915653/500000000000)⟩, ⟨245, false, (292590325611/500000000000)⟩, ⟨123, false, (154726503789/250000000000)⟩, ⟨235, false, (711887/1000000)⟩, ⟨69, false, (507820711239/1000000000000)⟩, ⟨15, false, (7736554619/12500000000)⟩, ⟨49, false, (80977862301/100000000000)⟩, ⟨14, false, (92347/125000)⟩, ⟨39, false, (7921504937/10000000000)⟩, ⟨13, false, (7736554619/12500000000)⟩, ⟨35, false, (83777/100000)⟩, ⟨24, false, (309126327961/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (14216425799/100000000000)⟩, ⟨145, true, (37428440439/250000000000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (38740783363/62500000000)⟩, ⟨349, true, (8845962559/25000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (302071/500000)⟩, ⟨345, true, (16223/100000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (207409674389/500000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (10533671659/15625000000)⟩, ⟨28, true, (279/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppmppp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,1,9) false (12535166059/20000000000) (by decide) (by decide +kernel) (by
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
    cap_seed hs (3,5,1) true (83777/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppp.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((83777/100000))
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
    cap_seed hs (2,4,5) true (292590325611/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppp.Stage1.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((292590325611/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (154726503789/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppp.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((154726503789/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (711887/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppp.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((711887/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,6,9) true (507820711239/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppp.Stage1.terminalBox 0 6 9 true
              [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12])] ((507820711239/1000000000000))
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
    cap_seed hs (0,4,9) true (80977862301/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppp.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((80977862301/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (92347/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppp.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((92347/125000))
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
    cap_seed hs (0,2,4) true (309126327961/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppp.Stage1.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((309126327961/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (14216425799/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppp.Stage1.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-14216425799/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,1) true (37428440439/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppp.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-37428440439/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (38740783363/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppp.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-38740783363/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (8845962559/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppp.Stage1.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-8845962559/25000000000))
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
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (207409674389/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppp.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-207409674389/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (10533671659/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppp.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-10533671659/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,4,5,1,6⟩
def clause : Clause := [[(1,[245, 126]), (-1,[124, 256]), (-1,[246, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,1,6,9⟩
def clause : Clause := [[(1,[13, 369]), (-1,[36, 139]), (-1,[39, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨6,0,3,1,9⟩
def clause : Clause := [[(-1,[36, 169]), (1,[16, 369]), (-1,[69, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨9,0,3,6,7⟩
def clause : Clause := [[(-1,[39, 679]), (1,[69, 379]), (-1,[79, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 0 6 3 4 1 8
def clause : Clause := [[(-1,[134, 68]), (-1,[148, 36]), (1,[138, 46]), (-1,[348, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 0 7 2 4 5 1
def clause : Clause := [[(-1,[245, 17]), (-1,[145, 27]), (1,[125, 47]), (-1,[124, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 3 1 0 6 7 9
def clause : Clause := [[(1,[67, 139]), (-1,[679, 13]), (-1,[79, 136]), (-1,[69, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (1,[456, 123]), (-1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 6 7 3 4 1 9
def clause : Clause := [[(-1,[134, 679]), (-1,[149, 367]), (1,[139, 467]), (-1,[349, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,1,2)]), (-1,[(1,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C21

namespace C22
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.fan (0,5,9) 7
def clause : Clause := [[(1,[59]), (-1,[57]), (-1,[579]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.supportPent (4,5,9,7,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C27

namespace C28
def terms : SignedPoly := earSupportTerms (4,5,1,0,2) true (370881/250000)
def clause : Clause := [(terms.index facts).getD []]
end C28

namespace C29
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 3 1 0 4 5 7
def clause : Clause := [[(-1,[45, 137]), (-1,[457, 13]), (-1,[57, 134]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.plucker ⟨9,0,3,4,5⟩
def clause : Clause := [[(-1,[39, 459]), (1,[49, 359]), (-1,[59, 349])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 2 6 0 3 5 9
def clause : Clause := [[(1,[35, 269]), (-1,[359, 26]), (-1,[59, 236]), (-1,[39, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppmppp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    signed_clause hs C21.terms (by
      have hS := p.triangle_spread (i := 4) (j := 7) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 1) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 1) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 1)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 4) (W 1) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C21.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 1) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,5,9,7,6) true (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 4 5 1 0 2 true (193/500) (66/125) (38/125) (370881/250000) (by decide +kernel) (by norm_num)
      (square_floor hs (4,5,1) true (193/500) (37428440439/250000000000) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (4,5,1) true (37428440439/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppp.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-37428440439/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh])))
      (square_floor hs (5,1,0) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,1,0) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,0,2) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,0,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [13, 53, 44], ⟨369, false, (420151/1000000)⟩⟩, ⟨.polynomial 1, [40, 38, 27], ⟨245, true, (82041/250000)⟩⟩, ⟨.polynomial 1, [8, 41, 39], ⟨456, false, (399181/1000000)⟩⟩, ⟨.polynomial 2, [43, 40, 42, 41, 9], ⟨126, true, (176219/1000000)⟩⟩, ⟨.polynomial 3, [59, 35, 57, 36, 18], ⟨356, true, (97219/500000)⟩⟩, ⟨.polynomial 4, [58, 34, 56, 36, 19], ⟨369, true, (146203/1000000)⟩⟩, ⟨.polynomial 5, [41, 31, 40, 33, 9], ⟨148, true, (11643/62500)⟩⟩, ⟨.polynomial 6, [42, 28, 36, 34, 9], ⟨149, true, (116923/1000000)⟩⟩]
def state0 : List Endpoint := [⟨149, true, (116923/1000000)⟩, ⟨148, true, (11643/62500)⟩, ⟨369, true, (146203/1000000)⟩, ⟨356, true, (97219/500000)⟩, ⟨126, true, (176219/1000000)⟩, ⟨456, false, (399181/1000000)⟩, ⟨245, true, (82041/250000)⟩, ⟨369, false, (420151/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [61, 27, 52, 39, 7], ⟨16, true, (15439/125000)⟩⟩, ⟨.polynomial 8, [60, 26, 52, 3, 18], ⟨379, true, (15387/100000)⟩⟩, ⟨.polynomial 9, [45, 55, 3, 63, 44, 1, 11], ⟨46, true, (17603/125000)⟩⟩, ⟨.polynomial 10, [9, 58, 38, 68, 51, 60, 15], ⟨47, true, (68919/500000)⟩⟩, ⟨.polynomial 11, [29, 66, 55, 43, 56, 42, 12], ⟨67, true, (96597/1000000)⟩⟩, ⟨.polynomial 12, [11, 44, 50, 48, 52, 45, 20], ⟨456, true, (46647/200000)⟩⟩, ⟨.polynomial 13, [49, 31, 6, 42, 47, 34, 14], ⟨467, true, (19937/125000)⟩⟩, ⟨.polynomial 14, [73, 4, 54], ⟨24, true, (40853/125000)⟩⟩]
def state1 : List Endpoint := [⟨24, true, (40853/125000)⟩, ⟨467, true, (19937/125000)⟩, ⟨456, true, (46647/200000)⟩, ⟨67, true, (96597/1000000)⟩, ⟨47, true, (68919/500000)⟩, ⟨46, true, (17603/125000)⟩, ⟨379, true, (15387/100000)⟩, ⟨16, true, (15439/125000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [69, 3, 44], ⟨37, true, (282597/1000000)⟩⟩, ⟨.polynomial 16, [5, 64, 40], ⟨14, true, (161919/500000)⟩⟩, ⟨.polynomial 17, [60, 55, 13], ⟨235, true, (190219/500000)⟩⟩, ⟨.polynomial 18, [58, 56, 5], ⟨245, true, (83847/200000)⟩⟩, ⟨.polynomial 19, [50, 10, 38], ⟨139, true, (33987/100000)⟩⟩, ⟨.polynomial 20, [44, 6, 41], ⟨146, true, (43187/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [38, 61, 11, 80, 74, 63, 56], ⟨368, true, (60489/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,9, false⟩, [37, 54, 14, 76, 74, 2], ⟨369, true, (3107/20000)⟩⟩]
def state2 : List Endpoint := [⟨369, true, (3107/20000)⟩, ⟨368, true, (60489/500000)⟩, ⟨146, true, (43187/125000)⟩, ⟨139, true, (33987/100000)⟩, ⟨245, true, (83847/200000)⟩, ⟨235, true, (190219/500000)⟩, ⟨14, true, (161919/500000)⟩, ⟨37, true, (282597/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [36, 47, 71, 12, 72, 48, 45], ⟨579, true, (58207/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [35, 47, 72, 74, 83, 62, 21], ⟨267, true, (3297/31250)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [36, 48, 73, 75, 15, 12, 4], ⟨467, true, (185463/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,9, false⟩, [36, 44, 70, 14, 78, 3], ⟨379, true, (77773/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [36, 23, 65, 70, 85, 11, 77], ⟨67, true, (14721/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [35, 15, 66, 68, 88, 11, 79], ⟨16, true, (79623/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,5, true⟩, [36, 16, 67, 69, 38, 66], ⟨356, false, (459831/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,1, true⟩, [37, 17, 68, 70, 36, 58], ⟨146, false, (113309/200000)⟩⟩]
def state3 : List Endpoint := [⟨146, false, (113309/200000)⟩, ⟨356, false, (459831/1000000)⟩, ⟨16, true, (79623/500000)⟩, ⟨67, true, (14721/125000)⟩, ⟨379, true, (77773/500000)⟩, ⟨467, true, (185463/1000000)⟩, ⟨267, true, (3297/31250)⟩, ⟨579, true, (58207/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨146, false, (113309/200000)⟩, ⟨356, false, (459831/1000000)⟩, ⟨16, true, (79623/500000)⟩, ⟨67, true, (14721/125000)⟩, ⟨379, true, (77773/500000)⟩, ⟨467, true, (185463/1000000)⟩, ⟨267, true, (3297/31250)⟩, ⟨579, true, (58207/500000)⟩, ⟨368, true, (60489/500000)⟩, ⟨245, true, (83847/200000)⟩, ⟨235, true, (190219/500000)⟩, ⟨24, true, (40853/125000)⟩, ⟨148, true, (11643/62500)⟩, ⟨356, true, (97219/500000)⟩, ⟨456, false, (399181/1000000)⟩, ⟨138, false, (150891418677/250000000000)⟩, ⟨135, false, (83777/100000)⟩, ⟨125, false, (197666620039/250000000000)⟩, ⟨245, false, (292590325611/500000000000)⟩, ⟨123, false, (154726503789/250000000000)⟩, ⟨235, false, (711887/1000000)⟩, ⟨69, false, (507820711239/1000000000000)⟩, ⟨15, false, (7736554619/12500000000)⟩, ⟨49, false, (80977862301/100000000000)⟩, ⟨14, false, (92347/125000)⟩, ⟨13, false, (7736554619/12500000000)⟩, ⟨35, false, (83777/100000)⟩, ⟨24, false, (309126327961/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (37428440439/250000000000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (38740783363/62500000000)⟩, ⟨349, true, (8845962559/25000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (302071/500000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (207409674389/500000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 9, 12, 13, 16, 25, 27, 29, 33, 34, 36, 38, 39, 40, 41, 42, 43, 44, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 59, 60, 62, 63, 64, 65, 66, 67, 69, 70, 71, 73, 74, 75, 77, 78, 79, 81, 82, 83, 85, 88, 90, 91, 92] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [0, 31, 5, 34, 11, 59, 58], ⟨27, true, (65691/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 4,6, false⟩, [1, 32, 6, 35, 1], ⟨467, false, (76109/200000)⟩⟩, ⟨.polynomial 21, [8, 33], ⟨124, true, (352677/500000)⟩⟩, ⟨.polynomial 22, [59, 6, 40], ⟨37, true, (37971/125000)⟩⟩, ⟨.polynomial 23, [60, 54, 12], ⟨38, true, (153489/500000)⟩⟩, ⟨.polynomial 24, [58, 54, 12], ⟨59, true, (151207/500000)⟩⟩, ⟨.polynomial 25, [44, 10, 35], ⟨139, true, (170773/500000)⟩⟩, ⟨.polynomial 26, [41, 12, 38], ⟨146, true, (371463/1000000)⟩⟩]
def state4 : List Endpoint := [⟨146, true, (371463/1000000)⟩, ⟨139, true, (170773/500000)⟩, ⟨59, true, (151207/500000)⟩, ⟨38, true, (153489/500000)⟩, ⟨37, true, (37971/125000)⟩, ⟨124, true, (352677/500000)⟩, ⟨467, false, (76109/200000)⟩, ⟨27, true, (65691/500000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 2, [5, 52, 54, 53, 26], ⟨126, true, (178023/1000000)⟩⟩, ⟨.polynomial 4, [65, 2, 64, 48, 34], ⟨369, true, (155601/1000000)⟩⟩, ⟨.polynomial 8, [65, 38, 59, 0, 31], ⟨379, true, (19449/125000)⟩⟩, ⟨.polynomial 9, [54, 61, 23, 67, 53, 13, 26], ⟨46, true, (14633/100000)⟩⟩, ⟨.polynomial 10, [21, 64, 48, 11, 9, 65, 29], ⟨47, true, (78577/500000)⟩⟩, ⟨.polynomial 12, [22, 52, 57, 56, 59, 53, 32], ⟨456, true, (6173/25000)⟩⟩, ⟨.polynomial 14, [72, 2, 60], ⟨24, true, (33233/100000)⟩⟩, ⟨.polynomial 16, [2, 67, 49], ⟨14, true, (171577/500000)⟩⟩]
def state5 : List Endpoint := [⟨14, true, (171577/500000)⟩, ⟨24, true, (33233/100000)⟩, ⟨456, true, (6173/25000)⟩, ⟨47, true, (78577/500000)⟩, ⟨46, true, (14633/100000)⟩, ⟨379, true, (19449/125000)⟩, ⟨369, true, (155601/1000000)⟩, ⟨126, true, (178023/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 18, [62, 60, 2], ⟨245, true, (10823/25000)⟩⟩, ⟨.polynomial 19, [55, 6, 46], ⟨139, true, (42699/125000)⟩⟩, ⟨.polynomial 27, [4, 16], ⟨457, true, (38767/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [46, 65, 7, 77, 14, 66, 61], ⟨368, true, (125187/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,9, false⟩, [45, 59, 22, 76, 75, 2], ⟨369, true, (19451/125000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [45, 55, 73, 8, 15, 56, 53], ⟨579, true, (119361/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [44, 55, 74, 75, 80, 66, 13], ⟨267, true, (4231/40000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [45, 56, 75, 76, 11, 9, 15], ⟨467, true, (195273/1000000)⟩⟩]
def state6 : List Endpoint := [⟨467, true, (195273/1000000)⟩, ⟨267, true, (4231/40000)⟩, ⟨579, true, (119361/1000000)⟩, ⟨369, true, (19451/125000)⟩, ⟨368, true, (125187/1000000)⟩, ⟨457, true, (38767/250000)⟩, ⟨139, true, (42699/125000)⟩, ⟨245, true, (10823/25000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [44, 37, 68, 72, 23, 20, 77], ⟨67, true, (131017/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [43, 11, 69, 71, 84, 9, 79], ⟨16, true, (32463/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [26, 57, 2, 60, 11, 85, 84], ⟨27, true, (66143/500000)⟩⟩, ⟨.polynomial 28, [10, 54], ⟨45, true, (126251/500000)⟩⟩, ⟨.polynomial 21, [5, 59], ⟨124, true, (1129/1600)⟩⟩, ⟨.polynomial 29, [85, 3, 68], ⟨13, true, (69663/200000)⟩⟩, ⟨.polynomial 22, [86, 5, 67], ⟨37, true, (317017/1000000)⟩⟩, ⟨.polynomial 23, [87, 81, 11], ⟨38, true, (311187/1000000)⟩⟩]
def state7 : List Endpoint := [⟨38, true, (311187/1000000)⟩, ⟨37, true, (317017/1000000)⟩, ⟨13, true, (69663/200000)⟩, ⟨124, true, (1129/1600)⟩, ⟨45, true, (126251/500000)⟩, ⟨27, true, (66143/500000)⟩, ⟨16, true, (32463/200000)⟩, ⟨67, true, (131017/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨38, true, (311187/1000000)⟩, ⟨37, true, (317017/1000000)⟩, ⟨13, true, (69663/200000)⟩, ⟨124, true, (1129/1600)⟩, ⟨45, true, (126251/500000)⟩, ⟨27, true, (66143/500000)⟩, ⟨16, true, (32463/200000)⟩, ⟨467, true, (195273/1000000)⟩, ⟨579, true, (119361/1000000)⟩, ⟨369, true, (19451/125000)⟩, ⟨457, true, (38767/250000)⟩, ⟨245, true, (10823/25000)⟩, ⟨467, false, (76109/200000)⟩, ⟨146, false, (113309/200000)⟩, ⟨356, false, (459831/1000000)⟩, ⟨235, true, (190219/500000)⟩, ⟨148, true, (11643/62500)⟩, ⟨356, true, (97219/500000)⟩, ⟨456, false, (399181/1000000)⟩, ⟨138, false, (150891418677/250000000000)⟩, ⟨135, false, (83777/100000)⟩, ⟨245, false, (292590325611/500000000000)⟩, ⟨123, false, (154726503789/250000000000)⟩, ⟨235, false, (711887/1000000)⟩, ⟨15, false, (7736554619/12500000000)⟩, ⟨49, false, (80977862301/100000000000)⟩, ⟨14, false, (92347/125000)⟩, ⟨35, false, (83777/100000)⟩, ⟨24, false, (309126327961/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (38740783363/62500000000)⟩, ⟨349, true, (8845962559/25000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (302071/500000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (207409674389/500000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 13, 15, 30, 32, 33, 42, 44, 45, 46, 47, 48, 50, 51, 52, 54, 55, 56, 58, 59, 60, 62, 63, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 24, [52, 48, 8], ⟨59, true, (305361/1000000)⟩⟩, ⟨.polynomial 26, [35, 8, 32], ⟨146, true, (381273/1000000)⟩⟩, ⟨.polynomial 2, [5, 45, 47, 46, 23], ⟨126, true, (89033/500000)⟩⟩, ⟨.polynomial 9, [45, 52, 19, 58, 44, 9, 22], ⟨46, true, (146803/1000000)⟩⟩, ⟨.polynomial 30, [8, 41, 14, 6, 56, 46, 24], ⟨47, true, (79783/500000)⟩⟩, ⟨.polynomial 12, [16, 43, 48, 47, 50, 44, 27], ⟨456, true, (15561/62500)⟩⟩, ⟨.polynomial 14, [63, 2, 51], ⟨24, true, (332803/1000000)⟩⟩, ⟨.polynomial 16, [2, 58, 41], ⟨14, true, (172783/500000)⟩⟩]
def state8 : List Endpoint := [⟨14, true, (172783/500000)⟩, ⟨24, true, (332803/1000000)⟩, ⟨456, true, (15561/62500)⟩, ⟨47, true, (79783/500000)⟩, ⟨46, true, (146803/1000000)⟩, ⟨126, true, (89033/500000)⟩, ⟨146, true, (381273/1000000)⟩, ⟨59, true, (305361/1000000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 18, [53, 51, 2], ⟨245, true, (13593/31250)⟩⟩, ⟨.polynomial 27, [3, 21], ⟨457, true, (156359/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [38, 55, 6, 67, 10, 56, 51], ⟨368, true, (6291/50000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [37, 45, 62, 6, 10, 46, 43], ⟨579, true, (29933/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [36, 45, 63, 64, 69, 55, 9], ⟨267, true, (52891/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [37, 46, 64, 65, 9, 7, 11], ⟨467, true, (197387/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [37, 31, 57, 61, 19, 15, 66], ⟨67, true, (26599/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [36, 9, 58, 60, 73, 7, 68], ⟨16, true, (162699/1000000)⟩⟩]
def state9 : List Endpoint := [⟨16, true, (162699/1000000)⟩, ⟨67, true, (26599/200000)⟩, ⟨467, true, (197387/1000000)⟩, ⟨267, true, (52891/500000)⟩, ⟨579, true, (29933/250000)⟩, ⟨368, true, (6291/50000)⟩, ⟨457, true, (156359/1000000)⟩, ⟨245, true, (13593/31250)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [29, 47, 2, 50, 9, 74, 73], ⟨27, true, (33091/250000)⟩⟩, ⟨.polynomial 28, [8, 45], ⟨45, true, (253701/1000000)⟩⟩, ⟨.polynomial 21, [5, 49], ⟨124, true, (22051/31250)⟩⟩, ⟨.polynomial 29, [74, 3, 57], ⟨13, true, (348699/1000000)⟩⟩, ⟨.polynomial 22, [75, 5, 56], ⟨37, true, (63799/200000)⟩⟩, ⟨.polynomial 23, [76, 70, 10], ⟨38, true, (15591/50000)⟩⟩, ⟨.polynomial 24, [74, 70, 10], ⟨59, true, (76433/250000)⟩⟩, ⟨.polynomial 31, [70, 10, 59], ⟨237, true, (145891/500000)⟩⟩]
def state10 : List Endpoint := [⟨237, true, (145891/500000)⟩, ⟨59, true, (76433/250000)⟩, ⟨38, true, (15591/50000)⟩, ⟨37, true, (63799/200000)⟩, ⟨13, true, (348699/1000000)⟩, ⟨124, true, (22051/31250)⟩, ⟨45, true, (253701/1000000)⟩, ⟨27, true, (33091/250000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 26, [58, 10, 55], ⟨146, true, (383387/1000000)⟩⟩, ⟨.polynomial 9, [67, 74, 41, 80, 66, 9, 44], ⟨46, true, (73431/500000)⟩⟩, ⟨.polynomial 30, [8, 63, 16, 6, 78, 68, 46], ⟨47, true, (40077/250000)⟩⟩, ⟨.polynomial 12, [18, 65, 70, 69, 72, 66, 49], ⟨456, true, (49857/200000)⟩⟩, ⟨.polynomial 14, [85, 2, 73], ⟨24, true, (166431/500000)⟩⟩, ⟨.polynomial 16, [2, 80, 63], ⟨14, true, (86577/250000)⟩⟩, ⟨.polynomial 18, [75, 73, 2], ⟨245, true, (87057/200000)⟩⟩, ⟨.polynomial 27, [3, 43], ⟨457, true, (156553/1000000)⟩⟩]
def state11 : List Endpoint := [⟨457, true, (156553/1000000)⟩, ⟨245, true, (87057/200000)⟩, ⟨14, true, (86577/250000)⟩, ⟨24, true, (166431/500000)⟩, ⟨456, true, (49857/200000)⟩, ⟨47, true, (40077/250000)⟩, ⟨46, true, (73431/500000)⟩, ⟨146, true, (383387/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [60, 77, 6, 89, 10, 78, 73], ⟨368, true, (25183/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [59, 67, 84, 6, 10, 68, 65], ⟨579, true, (119779/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [58, 67, 85, 86, 8, 6, 9], ⟨467, true, (6181/31250)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [58, 52, 78, 82, 18, 14, 87], ⟨67, true, (5331/40000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [57, 8, 79, 81, 94, 6, 89], ⟨16, true, (162817/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [50, 68, 2, 71, 8, 95, 94], ⟨27, true, (66187/500000)⟩⟩, ⟨.polynomial 28, [7, 66], ⟨45, true, (253881/1000000)⟩⟩, ⟨.polynomial 29, [94, 2, 77], ⟨13, true, (348817/1000000)⟩⟩]
def state12 : List Endpoint := [⟨13, true, (348817/1000000)⟩, ⟨45, true, (253881/1000000)⟩, ⟨27, true, (66187/500000)⟩, ⟨16, true, (162817/1000000)⟩, ⟨67, true, (5331/40000)⟩, ⟨467, true, (6181/31250)⟩, ⟨579, true, (119779/1000000)⟩, ⟨368, true, (25183/200000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨13, true, (348817/1000000)⟩, ⟨45, true, (253881/1000000)⟩, ⟨27, true, (66187/500000)⟩, ⟨16, true, (162817/1000000)⟩, ⟨67, true, (5331/40000)⟩, ⟨467, true, (6181/31250)⟩, ⟨579, true, (119779/1000000)⟩, ⟨368, true, (25183/200000)⟩, ⟨457, true, (156553/1000000)⟩, ⟨245, true, (87057/200000)⟩, ⟨237, true, (145891/500000)⟩, ⟨124, true, (22051/31250)⟩, ⟨369, true, (19451/125000)⟩, ⟨467, false, (76109/200000)⟩, ⟨146, false, (113309/200000)⟩, ⟨356, false, (459831/1000000)⟩, ⟨235, true, (190219/500000)⟩, ⟨148, true, (11643/62500)⟩, ⟨356, true, (97219/500000)⟩, ⟨456, false, (399181/1000000)⟩, ⟨138, false, (150891418677/250000000000)⟩, ⟨135, false, (83777/100000)⟩, ⟨245, false, (292590325611/500000000000)⟩, ⟨123, false, (154726503789/250000000000)⟩, ⟨235, false, (711887/1000000)⟩, ⟨15, false, (7736554619/12500000000)⟩, ⟨49, false, (80977862301/100000000000)⟩, ⟨14, false, (92347/125000)⟩, ⟨35, false, (83777/100000)⟩, ⟨24, false, (309126327961/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (38740783363/62500000000)⟩, ⟨349, true, (8845962559/25000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (302071/500000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 16, 21, 49, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 22, [55, 4, 37], ⟨37, true, (12771/40000)⟩⟩, ⟨.polynomial 23, [56, 50, 8], ⟨38, true, (62383/200000)⟩⟩, ⟨.polynomial 24, [54, 50, 8], ⟨59, true, (305779/1000000)⟩⟩, ⟨.polynomial 26, [38, 8, 35], ⟨146, true, (23987/62500)⟩⟩, ⟨.polynomial 9, [47, 53, 21, 59, 46, 7, 24], ⟨46, true, (459/3125)⟩⟩, ⟨.polynomial 30, [6, 43, 13, 5, 57, 48, 26], ⟨47, true, (160431/1000000)⟩⟩, ⟨.polynomial 12, [15, 45, 50, 49, 51, 46, 29], ⟨456, true, (249331/1000000)⟩⟩, ⟨.polynomial 14, [64, 2, 52], ⟨24, true, (4161/12500)⟩⟩]
def state13 : List Endpoint := [⟨24, true, (4161/12500)⟩, ⟨456, true, (249331/1000000)⟩, ⟨47, true, (160431/1000000)⟩, ⟨46, true, (459/3125)⟩, ⟨146, true, (23987/62500)⟩, ⟨59, true, (305779/1000000)⟩, ⟨38, true, (62383/200000)⟩, ⟨37, true, (12771/40000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 16, [2, 59, 43], ⟨14, true, (346431/1000000)⟩⟩, ⟨.polynomial 18, [54, 53, 2], ⟨245, true, (435331/1000000)⟩⟩, ⟨.polynomial 27, [3, 23], ⟨457, true, (78291/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [40, 56, 6, 68, 9, 57, 53], ⟨368, true, (12593/100000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [39, 47, 63, 6, 9, 48, 45], ⟨579, true, (23957/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [38, 47, 64, 65, 8, 6, 9], ⟨467, true, (12367/62500)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [38, 32, 58, 61, 16, 13, 66], ⟨67, true, (66657/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [37, 8, 59, 60, 73, 6, 68], ⟨16, true, (40709/250000)⟩⟩]
def state14 : List Endpoint := [⟨16, true, (40709/250000)⟩, ⟨67, true, (66657/500000)⟩, ⟨467, true, (12367/62500)⟩, ⟨579, true, (23957/200000)⟩, ⟨368, true, (12593/100000)⟩, ⟨457, true, (78291/500000)⟩, ⟨245, true, (435331/1000000)⟩, ⟨14, true, (346431/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [30, 48, 2, 51, 8, 74, 73], ⟨27, true, (16547/125000)⟩⟩, ⟨.polynomial 28, [7, 46], ⟨45, true, (63477/250000)⟩⟩, ⟨.polynomial 29, [73, 2, 57], ⟨13, true, (87209/250000)⟩⟩, ⟨.polynomial 22, [74, 4, 56], ⟨37, true, (159657/500000)⟩⟩, ⟨.polynomial 23, [75, 69, 8], ⟨38, true, (31193/100000)⟩⟩, ⟨.polynomial 24, [73, 69, 8], ⟨59, true, (61157/200000)⟩⟩, ⟨.polynomial 26, [57, 8, 54], ⟨146, true, (5998/15625)⟩⟩, ⟨.polynomial 32, [77, 59, 1, 64, 49], ⟨359, true, (106659/500000)⟩⟩]
def state15 : List Endpoint := [⟨359, true, (106659/500000)⟩, ⟨146, true, (5998/15625)⟩, ⟨59, true, (61157/200000)⟩, ⟨38, true, (31193/100000)⟩, ⟨37, true, (159657/500000)⟩, ⟨13, true, (87209/250000)⟩, ⟨45, true, (63477/250000)⟩, ⟨27, true, (16547/125000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 9, [67, 73, 41, 79, 66, 8, 44], ⟨46, true, (146883/1000000)⟩⟩, ⟨.polynomial 33, [1, 82, 3, 72, 79, 69, 53], ⟨269, true, (26933/200000)⟩⟩, ⟨.polynomial 30, [8, 64, 15, 7, 78, 69, 47], ⟨47, true, (160449/1000000)⟩⟩, ⟨.polynomial 12, [17, 66, 71, 70, 72, 67, 50], ⟨456, true, (124669/500000)⟩⟩, ⟨.polynomial 14, [85, 3, 73], ⟨24, true, (332883/1000000)⟩⟩, ⟨.polynomial 34, [76, 3, 41], ⟨239, true, (383273/1000000)⟩⟩, ⟨.polynomial 18, [75, 74, 2], ⟨245, true, (217669/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [60, 76, 6, 88, 10, 77, 73], ⟨368, true, (31483/250000)⟩⟩]
def state16 : List Endpoint := [⟨368, true, (31483/250000)⟩, ⟨245, true, (217669/500000)⟩, ⟨239, true, (383273/1000000)⟩, ⟨24, true, (332883/1000000)⟩, ⟨456, true, (124669/500000)⟩, ⟨47, true, (160449/1000000)⟩, ⟨269, true, (26933/200000)⟩, ⟨46, true, (146883/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨368, true, (31483/250000)⟩, ⟨245, true, (217669/500000)⟩, ⟨239, true, (383273/1000000)⟩, ⟨24, true, (332883/1000000)⟩, ⟨456, true, (124669/500000)⟩, ⟨47, true, (160449/1000000)⟩, ⟨46, true, (146883/1000000)⟩, ⟨146, true, (5998/15625)⟩, ⟨59, true, (61157/200000)⟩, ⟨37, true, (159657/500000)⟩, ⟨27, true, (16547/125000)⟩, ⟨237, true, (145891/500000)⟩, ⟨124, true, (22051/31250)⟩, ⟨146, false, (113309/200000)⟩, ⟨356, false, (459831/1000000)⟩, ⟨235, true, (190219/500000)⟩, ⟨356, true, (97219/500000)⟩, ⟨456, false, (399181/1000000)⟩, ⟨235, false, (711887/1000000)⟩, ⟨15, false, (7736554619/12500000000)⟩, ⟨14, false, (92347/125000)⟩, ⟨679, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (38740783363/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (302071/500000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 7, 9, 10, 12, 15, 42, 43, 46, 47, 48, 50, 51, 56, 57, 59, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [20, 26, 39, 5, 8, 27, 24], ⟨579, true, (59893/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [20, 26, 40, 41, 7, 5, 8], ⟨467, true, (3092/15625)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [20, 18, 35, 37, 12, 11, 42], ⟨67, true, (3333/25000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [16, 26, 1, 29, 6, 48, 47], ⟨27, true, (132377/1000000)⟩⟩, ⟨.polynomial 22, [46, 1, 32], ⟨37, true, (7983/25000)⟩⟩, ⟨.polynomial 23, [47, 42, 5], ⟨38, true, (77983/250000)⟩⟩, ⟨.polynomial 24, [46, 42, 5], ⟨59, true, (152893/500000)⟩⟩, ⟨.polynomial 12, [8, 36, 40, 39, 41, 37, 24], ⟨123, true, (193293/500000)⟩⟩]
def state17 : List Endpoint := [⟨123, true, (193293/500000)⟩, ⟨59, true, (152893/500000)⟩, ⟨38, true, (77983/250000)⟩, ⟨37, true, (7983/25000)⟩, ⟨27, true, (132377/1000000)⟩, ⟨67, true, (3333/25000)⟩, ⟨467, true, (3092/15625)⟩, ⟨579, true, (59893/500000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [26, 24, 41, 43, 4, 3, 48], ⟨67, true, (133321/1000000)⟩⟩, ⟨.polynomial 22, [51, 0, 37], ⟨37, true, (319321/1000000)⟩⟩]
def state18 : List Endpoint := [⟨37, true, (319321/1000000)⟩, ⟨67, true, (133321/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-77983/250000),[])]
def factor2 : Polynomial := [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12]), ((-347/500),[])]
def factor3 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-152893/500000),[])]
def factor4 : Polynomial := [(1,[2]), (-1,[1]), ((-190219/500000),[])]
def factor5 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-383273/1000000),[])]
def factor6 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-193293/500000),[])]
def factor7 : Polynomial := [(1,[5]), (-1,[1, 5]), (1,[1, 3]), ((-22051/31250),[])]
def factor8 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-145891/500000),[])]
def factor12 : Polynomial := [(-1,[8, 13]), (1,[7, 8]), (1,[6, 13]), (1,[9, 12]), (-1,[6, 9]), (-1,[7, 12]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[8, 13]), (-1,[0, 8]), (-1,[9, 12]), (1,[0, 12]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8]), ((-319321/1000000),[])]
def factor18 : Polynomial := [(1,[2]),(-1,[4])]
def factor19 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation24
def rel : Relation := Relation.quad (0,2,6,9) [7] false
end CoordinateRelation24
def factor24 : Polynomial := [(1,[1, 7]), (-1,[0, 1]), (1,[6, 13]), (-1,[7, 12]), (1,[0, 12]), ((-449/1000),[])]
namespace CoordinateRelation25
def terms : SignedPoly := earSupportTerms (5,9,1,6,3) true (323761/250000)
end CoordinateRelation25
def factor25 : Polynomial := [((459831/1000000),[4, 13]), ((835213/1000000),[2, 13]), ((-459831/1000000),[12]), ((-835213/1000000),[2]), ((-323761/250000),[6, 13]), ((323761/250000),[6]), ((323761/250000),[7, 12]), ((-323761/250000),[4, 7])]
def factor26 : Polynomial := [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10]), ((-279/1000),[])]
def factor27 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state18, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨38, true, (77983/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((77983/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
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
  · have he := hb (⟨59, true, (152893/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((152893/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (190219/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((190219/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (383273/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((383273/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (193293/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((193293/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨124, true, (22051/31250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,1) true hs (by decide) (by decide +kernel)
    change (((22051/31250):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,1)) at he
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
  · have he := hb (⟨237, true, (145891/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((145891/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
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
  · have he := hb (⟨37, true, (319321/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,7) true hs (by decide) (by decide +kernel)
    change (((319321/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,6,9) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation24.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation24.rel.index facts true).getD [] = (CoordinateRelation24.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation24.rel.terms) hs (by decide +kernel) hr
    unfold factor24
    norm_num [CoordinateRelation24.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := ear_support_clause hs 5 9 1 6 3 true (3049/10000) (2641/5000) (3049/10000) (323761/250000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (5,9,1) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨159, true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (9,1,6) true (2641/5000) (279/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨169, true, (279/1000)⟩) (by decide +kernel)))
      (square_floor hs (1,6,3) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨136, true, (93/1000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation25.terms) hs (by decide +kernel) hr
    have hU := hb (⟨356, false, (459831/1000000)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,6)) ≤ (((459831/1000000):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds true (Bracket.eval W (3,5,9)) :=
      Bracket.read_sound (b := (3,5,9)) (sg := true) hs (by decide +kernel)
    have hy : 0 ≤ sgArea true (Bracket.eval W (3,5,9)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor25
    norm_num [CoordinateRelation25.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
  · have he := hb (⟨28, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,8)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((140139/1000000),(199111/500000)), ((127739/1000000),(194663/500000)), ((364291/500000),(208303/250000)), ((309733/500000),(208303/250000)), ((309733/500000),(208303/250000)), ((77941/125000),(434093/500000)), ((181673/500000),(579827/1000000)), ((154233/1000000),(35507/100000)), ((153753/1000000),(434959/1000000)), ((450223/1000000),(770219/1000000)), ((930081/1000000),1), ((138411/500000),(491771/1000000)), ((127739/1000000),(478793/1000000)), ((44547/50000),1)]

def box0 : Box := [((65319/500000),(3293/8000)), ((125883/1000000),(454497/1000000)), ((9061/12500),(83777/100000)), ((302071/500000),(83777/100000)), ((302071/500000),(83777/100000)), ((302071/500000),(217347/250000)), ((175921/500000),(14673/25000)), ((149999/1000000),(374537/1000000)), ((145577/1000000),(448469/1000000)), ((100581/250000),(772609/1000000)), ((922641/1000000),1), ((271607/1000000),(251223/500000)), ((125883/1000000),(243017/500000)), ((882853/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(65319/500000)⟩, ⟨1,11,true,(271607/1000000)⟩, ⟨2,0,false,(3293/8000)⟩, ⟨2,2,true,(9061/12500)⟩, ⟨2,13,true,(882853/1000000)⟩, ⟨3,12,false,(243017/500000)⟩, ⟨4,1,false,(114333/250000)⟩, ⟨5,1,false,(454497/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmppmppp.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((65319/500000),(3293/8000)), ((125883/1000000),(196553/500000)), ((9061/12500),(835737/1000000)), ((609641/1000000),(83777/100000)), ((302071/500000),(83777/100000)), ((620041/1000000),(434681/500000)), ((175921/500000),(116913/200000)), ((149999/1000000),(374537/1000000)), ((145577/1000000),(448469/1000000)), ((100581/250000),(772609/1000000)), ((925083/1000000),1), ((271607/1000000),(62467/125000)), ((125883/1000000),(243017/500000)), ((882853/1000000),1)]
def cutGroup1 : List Cut := [⟨6,1,false,(196553/500000)⟩, ⟨7,5,true,(620041/1000000)⟩, ⟨8,2,false,(835737/1000000)⟩, ⟨8,3,true,(609641/1000000)⟩, ⟨8,10,true,(925083/1000000)⟩, ⟨8,11,false,(62467/125000)⟩, ⟨9,5,false,(434681/500000)⟩, ⟨10,6,false,(116913/200000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((65319/500000),(3293/8000)), ((125883/1000000),(196553/500000)), ((9061/12500),(835737/1000000)), ((609641/1000000),(83777/100000)), ((302071/500000),(835737/1000000)), ((620041/1000000),(434681/500000)), ((175921/500000),(116913/200000)), ((7527/50000),(92533/250000)), ((147577/1000000),(222447/500000)), ((443177/1000000),(771763/1000000)), ((925083/1000000),1), ((271607/1000000),(62467/125000)), ((125883/1000000),(243017/500000)), ((882853/1000000),1)]
def cutGroup2 : List Cut := [⟨11,9,true,(82209/200000)⟩, ⟨12,8,false,(222447/500000)⟩, ⟨13,9,false,(771763/1000000)⟩, ⟨14,7,true,(7527/50000)⟩, ⟨15,7,false,(92533/250000)⟩, ⟨16,8,true,(147577/1000000)⟩, ⟨17,9,true,(443177/1000000)⟩, ⟨18,4,false,(835737/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((32753/250000),(3293/8000)), ((6301/50000),(196553/500000)), ((9061/12500),(835737/1000000)), ((609641/1000000),(835737/1000000)), ((609641/1000000),(835737/1000000)), ((620041/1000000),(217247/250000)), ((71001/200000),(116913/200000)), ((7527/50000),(35507/100000)), ((147577/1000000),(222447/500000)), ((443177/1000000),(771763/1000000)), ((925083/1000000),1), ((271607/1000000),(62467/125000)), ((6301/50000),(243017/500000)), ((882853/1000000),1)]
def cutGroup3 : List Cut := [⟨19,0,true,(32753/250000)⟩, ⟨20,5,false,(217247/250000)⟩, ⟨21,12,true,(6301/50000)⟩, ⟨22,1,true,(6301/50000)⟩, ⟨23,3,false,(835737/1000000)⟩, ⟨23,4,true,(609641/1000000)⟩, ⟨24,6,true,(71001/200000)⟩, ⟨25,7,false,(35507/100000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((136021/1000000),(405307/1000000)), ((126881/1000000),(196553/500000)), ((726741/1000000),(835737/1000000)), ((609641/1000000),(835737/1000000)), ((609641/1000000),(835737/1000000)), ((620041/1000000),(217247/250000)), ((71001/200000),(116913/200000)), ((7527/50000),(35507/100000)), ((147577/1000000),(222447/500000)), ((443177/1000000),(771763/1000000)), ((925083/1000000),1), ((137047/500000),(62467/125000)), ((6301/50000),(48181/100000)), ((22183/25000),1)]
def cutGroup4 : List Cut := [⟨0,0,true,(65519/500000)⟩, ⟨26,0,true,(136021/1000000)⟩, ⟨27,1,true,(126881/1000000)⟩, ⟨1,11,true,(137047/500000)⟩, ⟨2,0,false,(405307/1000000)⟩, ⟨2,2,true,(726741/1000000)⟩, ⟨2,13,true,(22183/25000)⟩, ⟨3,12,false,(48181/100000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((136021/1000000),(405307/1000000)), ((126881/1000000),(97717/250000)), ((726741/1000000),(166883/200000)), ((61443/100000),(835737/1000000)), ((609641/1000000),(835737/1000000)), ((311073/500000),(868803/1000000)), ((71001/200000),(116913/200000)), ((7527/50000),(35507/100000)), ((147577/1000000),(222447/500000)), ((443177/1000000),(771763/1000000)), ((927639/1000000),1), ((137047/500000),(495401/1000000)), ((126881/1000000),(48181/100000)), ((22183/25000),1)]
def cutGroup5 : List Cut := [⟨28,12,true,(126881/1000000)⟩, ⟨6,1,false,(97717/250000)⟩, ⟨7,5,true,(311073/500000)⟩, ⟨8,2,false,(166883/200000)⟩, ⟨8,3,true,(61443/100000)⟩, ⟨8,10,true,(927639/1000000)⟩, ⟨8,11,false,(495401/1000000)⟩, ⟨9,5,false,(868803/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((136021/1000000),(405307/1000000)), ((126881/1000000),(97717/250000)), ((726741/1000000),(166883/200000)), ((61443/100000),(835737/1000000)), ((609641/1000000),(166883/200000)), ((311073/500000),(434279/500000)), ((71001/200000),(58279/100000)), ((152473/1000000),(35507/100000)), ((152749/1000000),(219261/500000)), ((55903/125000),(192731/250000)), ((927639/1000000),1), ((137047/500000),(495401/1000000)), ((126881/1000000),(48181/100000)), ((22183/25000),1)]
def cutGroup6 : List Cut := [⟨10,6,false,(58279/100000)⟩, ⟨12,8,false,(219261/500000)⟩, ⟨13,9,false,(192731/250000)⟩, ⟨14,7,true,(152473/1000000)⟩, ⟨16,8,true,(152749/1000000)⟩, ⟨17,9,true,(55903/125000)⟩, ⟨18,4,false,(166883/200000)⟩, ⟨20,5,false,(434279/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((140139/1000000),(405307/1000000)), ((127673/1000000),(97717/250000)), ((726741/1000000),(166883/200000)), ((61443/100000),(166883/200000)), ((61443/100000),(166883/200000)), ((311073/500000),(434279/500000)), ((4491/12500),(58279/100000)), ((152473/1000000),(35507/100000)), ((152749/1000000),(219261/500000)), ((55903/125000),(192731/250000)), ((927639/1000000),1), ((138411/500000),(495401/1000000)), ((31739/250000),(48181/100000)), ((22183/25000),1)]
def cutGroup7 : List Cut := [⟨21,12,true,(31739/250000)⟩, ⟨22,1,true,(31739/250000)⟩, ⟨23,3,false,(166883/200000)⟩, ⟨23,4,true,(61443/100000)⟩, ⟨24,6,true,(4491/12500)⟩, ⟨26,0,true,(140139/1000000)⟩, ⟨27,1,true,(127673/1000000)⟩, ⟨1,11,true,(138411/500000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((140139/1000000),(199111/500000)), ((127673/1000000),(194663/500000)), ((364291/500000),(208303/250000)), ((61443/100000),(166883/200000)), ((61443/100000),(166883/200000)), ((77941/125000),(434279/500000)), ((4491/12500),(58279/100000)), ((152473/1000000),(35507/100000)), ((152749/1000000),(219261/500000)), ((55903/125000),(192731/250000)), ((927639/1000000),1), ((138411/500000),(495401/1000000)), ((127673/1000000),(478793/1000000)), ((44547/50000),1)]
def cutGroup8 : List Cut := [⟨2,0,false,(199111/500000)⟩, ⟨2,2,true,(364291/500000)⟩, ⟨2,13,true,(44547/50000)⟩, ⟨3,12,false,(478793/1000000)⟩, ⟨28,12,true,(127673/1000000)⟩, ⟨6,1,false,(194663/500000)⟩, ⟨7,5,true,(77941/125000)⟩, ⟨8,2,false,(208303/250000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((140139/1000000),(199111/500000)), ((127673/1000000),(194663/500000)), ((364291/500000),(208303/250000)), ((309733/500000),(166883/200000)), ((61443/100000),(166883/200000)), ((77941/125000),(868411/1000000)), ((4491/12500),(579827/1000000)), ((154233/1000000),(35507/100000)), ((152749/1000000),(434959/1000000)), ((55903/125000),(770219/1000000)), ((930081/1000000),1), ((138411/500000),(491771/1000000)), ((127673/1000000),(478793/1000000)), ((44547/50000),1)]
def cutGroup9 : List Cut := [⟨8,3,true,(309733/500000)⟩, ⟨8,10,true,(930081/1000000)⟩, ⟨8,11,false,(491771/1000000)⟩, ⟨9,5,false,(868411/1000000)⟩, ⟨10,6,false,(579827/1000000)⟩, ⟨12,8,false,(434959/1000000)⟩, ⟨13,9,false,(770219/1000000)⟩, ⟨14,7,true,(154233/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((140139/1000000),(199111/500000)), ((127739/1000000),(194663/500000)), ((364291/500000),(208303/250000)), ((309733/500000),(208303/250000)), ((309733/500000),(208303/250000)), ((77941/125000),(434093/500000)), ((4491/12500),(579827/1000000)), ((154233/1000000),(35507/100000)), ((153753/1000000),(434959/1000000)), ((450223/1000000),(770219/1000000)), ((930081/1000000),1), ((138411/500000),(491771/1000000)), ((127739/1000000),(478793/1000000)), ((44547/50000),1)]
def cutGroup10 : List Cut := [⟨16,8,true,(153753/1000000)⟩, ⟨17,9,true,(450223/1000000)⟩, ⟨18,4,false,(208303/250000)⟩, ⟨20,5,false,(434093/500000)⟩, ⟨21,12,true,(127739/1000000)⟩, ⟨22,1,true,(127739/1000000)⟩, ⟨23,3,false,(208303/250000)⟩, ⟨23,4,true,(309733/500000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def cutGroup11 : List Cut := [⟨24,6,true,(181673/500000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppmppp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state18, e.Holds (areaVars W)) :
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

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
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
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hAQS hBEP hBFP
  have hx := p.domain.area_vars
  have hr := clauses_hold p hbox hs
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
  have hkept8 := retain_endpoints hstate7 retainChecked8
  have hstate8 := replayWithCorners_sound hs hx hr hkept8 checked8
  have hstate9 := replayWithCorners_sound hs hx hr hstate8 checked9
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
  have hstate11 := replayWithCorners_sound hs hx hr hstate10 checked11
  have hstate12 := replayWithCorners_sound hs hx hr hstate11 checked12
  have hkept13 := retain_endpoints hstate12 retainChecked13
  have hstate13 := replayWithCorners_sound hs hx hr hkept13 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
  have hkept17 := retain_endpoints hstate16 retainChecked17
  have hstate17 := replayWithCorners_sound hs hx hr hkept17 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  exact coordinate_bounds p hbox hs hstate18


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (6,8,2) false, Bracket.fact (7,4,0) false, Bracket.fact (7,8,9) true, Bracket.fact (6,8,9) true, Bracket.fact (1,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,5,7) true, Bracket.fact (3,5,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,5,7) true, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) true, Bracket.fact (0,7,9) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) true :: Bracket.fact (0,7,9) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-24778704937/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-169893081863/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-767516259/100000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-136732573563/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,4,7) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,5,7) true) := by
    apply Bracket.fact_intro (2,5,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 7 false
            [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1])] ((85833194879/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,5,7) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,6,9) true) := by
    apply Bracket.fact_intro (2,6,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((5774704769/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,6,9) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-105075467823/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,7,8) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-2750279547/25000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (3,5,6) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-52394945899/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (3,5,7) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-133051371363/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (4,1,6) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-125935545487/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (4,6,9) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-21897977901/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb12 := (Bracket.fact (4,7,9) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-38250265867/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (5,6,8) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-82572616709/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (5,7,8) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    apply Bracket.fact_intro (1,6,8) true
    have hl := p.domain.abs_clearance (a := 1) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((-12164546309/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (1,6,8) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-38078907289/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb16 := (Bracket.fact (6,8,9) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (7,8,9) true) := by
    apply Bracket.fact_intro (7,8,9) true
    have hl := p.domain.abs_clearance (a := 7) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 7 8 9 false
            [(-1,[10, 13]), (1,[9, 10]), (1,[8, 13]), (1,[11, 12]), (-1,[8, 11]), (-1,[9, 12])] ((45904901689/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb17 := (Bracket.fact (7,8,9) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  let tb19 := (Bracket.fact (6,8,2) false) :: (Bracket.fact (7,4,0) false) :: tb17
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨0, .central true, .hull 4, .hull 5, false, false⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩]) ht17 (by rfl)
  exact ht19

def seeds : List Endpoint := [⟨139, false, (76527728721/125000000000)⟩, ⟨138, false, (59393680647/100000000000)⟩, ⟨135, false, (208303/250000)⟩, ⟨345, false, (22645922537/62500000000)⟩, ⟨125, false, (193675402699/250000000000)⟩, ⟨249, false, (872261/1000000)⟩, ⟨124, false, (431859228107/500000000000)⟩, ⟨245, false, (283826421109/500000000000)⟩, ⟨123, false, (306240890989/500000000000)⟩, ⟨235, false, (705473/1000000)⟩, ⟨15, false, (151654374241/250000000000)⟩, ⟨14, false, (728047/1000000)⟩, ⟨45, false, (281467110309/500000000000)⟩, ⟨39, false, (783544075759/1000000000000)⟩, ⟨38, false, (119042037347/250000000000)⟩, ⟨13, false, (151654374241/250000000000)⟩, ⟨34, false, (19016522197/25000000000)⟩, ⟨24, false, (28378745837/50000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (88943497831/250000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (7491408111/50000000000)⟩, ⟨145, true, (38369800971/250000000000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (79231127053/125000000000)⟩, ⟨349, true, (184074310487/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (77517936607/125000000000)⟩, ⟨345, true, (41697/250000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (54293069107/125000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (5869595277/62500000000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (13134847331/62500000000)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨58, true, (48175613463/100000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (85641201031/125000000000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,1,9) false (76527728721/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((76527728721/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (59393680647/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((59393680647/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (208303/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((208303/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (22645922537/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((22645922537/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (193675402699/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((193675402699/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (872261/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((872261/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (431859228107/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((431859228107/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (283826421109/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((283826421109/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (306240890989/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((306240890989/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (705473/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((705473/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (151654374241/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((151654374241/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (728047/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((728047/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (281467110309/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((281467110309/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (783544075759/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((783544075759/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (119042037347/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((119042037347/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (151654374241/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((151654374241/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (19016522197/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((19016522197/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (28378745837/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((28378745837/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (88943497831/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-88943497831/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (7491408111/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-7491408111/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,1) true (38369800971/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-38369800971/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (79231127053/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-79231127053/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (184074310487/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-184074310487/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (77517936607/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-77517936607/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (41697/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-41697/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (54293069107/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-54293069107/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,3,8) true (5869595277/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 8 false
              [(-1,[2, 11]), (1,[1, 11])] ((-5869595277/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,3,4) true (13134847331/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 false
              [(-1,[2, 3]), (1,[1, 3])] ((-13134847331/62500000000))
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
    floor_seed hs (0,5,8) false (48175613463/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-48175613463/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (85641201031/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-85641201031/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (-1,[36, 58]), (1,[38, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,4,5,1,6⟩
def clause : Clause := [[(1,[245, 126]), (-1,[124, 256]), (-1,[246, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,2,3,5,8⟩
def clause : Clause := [[(-1,[234, 458]), (-1,[245, 348]), (1,[248, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨6,0,3,1,9⟩
def clause : Clause := [[(-1,[36, 169]), (1,[16, 369]), (-1,[69, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 0 6 3 4 1 8
def clause : Clause := [[(-1,[134, 68]), (-1,[148, 36]), (1,[138, 46]), (-1,[348, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 0 7 2 4 5 1
def clause : Clause := [[(-1,[245, 17]), (-1,[145, 27]), (1,[125, 47]), (-1,[124, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 2 4 0 3 6 8
def clause : Clause := [[(-1,[36, 248]), (1,[368, 24]), (-1,[68, 234]), (-1,[38, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 3 1 0 6 7 9
def clause : Clause := [[(1,[67, 139]), (-1,[679, 13]), (-1,[79, 136]), (-1,[69, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (1,[456, 123]), (-1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 6 7 3 4 1 9
def clause : Clause := [[(-1,[134, 679]), (-1,[149, 367]), (1,[139, 467]), (-1,[349, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,1,2)]), (-1,[(1,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C23

namespace C24
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.fan (0,5,9) 7
def clause : Clause := [[(1,[59]), (-1,[57]), (-1,[579]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.plucker ⟨2,3,4,5,6⟩
def clause : Clause := [[(-1,[234, 256]), (-1,[235, 246]), (1,[236, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 2 4 3 5 1 6
def clause : Clause := [[(-1,[135, 246]), (-1,[156, 234]), (-1,[136, 245]), (1,[356, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.supportPent (4,5,9,7,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C32

namespace C33
def terms : SignedPoly := earSupportTerms (4,5,1,0,2) true (1495729/1000000)
def clause : Clause := [(terms.index facts).getD []]
end C33

namespace C34
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.plucker ⟨2,4,5,6,8⟩
def clause : Clause := [[(1,[245, 268]), (-1,[246, 258]), (-1,[248, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 3 1 0 4 5 7
def clause : Clause := [[(-1,[45, 137]), (-1,[457, 13]), (-1,[57, 134]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.plucker ⟨2,0,4,5,1⟩
def clause : Clause := [[(-1,[24, 125]), (1,[25, 124]), (-1,[12, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.plucker ⟨5,0,2,4,9⟩
def clause : Clause := [[(-1,[25, 459]), (1,[45, 259]), (-1,[59, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.plucker ⟨6,0,2,4,5⟩
def clause : Clause := [[(1,[26, 456]), (-1,[46, 256]), (-1,[56, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 1 7 2 4 5 6
def clause : Clause := [[(-1,[245, 167]), (1,[456, 127]), (-1,[256, 147]), (-1,[246, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 1 7 2 4 5 9
def clause : Clause := [[(-1,[245, 179]), (-1,[459, 127]), (-1,[259, 147]), (1,[249, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (0,6,9) 7
def clause : Clause := [[(1,[69]), (-1,[67]), (-1,[679]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    signed_clause hs C23.terms (by
      have hS := p.triangle_spread (i := 4) (j := 7) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 1) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 1) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 1)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 4) (W 1) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C23.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 1) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,5,9,7,6) true (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 4 5 1 0 2 true (391/1000) (66/125) (38/125) (1495729/1000000) (by decide +kernel) (by norm_num)
      (square_floor hs (4,5,1) true (391/1000) (38369800971/250000000000) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (4,5,1) true (38369800971/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-38369800971/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh])))
      (square_floor hs (5,1,0) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,1,0) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,0,2) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,0,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [13, 58, 48], ⟨369, false, (82309/200000)⟩⟩, ⟨.polynomial 1, [43, 41, 29], ⟨245, true, (83957/250000)⟩⟩, ⟨.polynomial 1, [9, 44, 42], ⟨456, false, (381653/1000000)⟩⟩, ⟨.polynomial 2, [63, 52, 61, 56, 17], ⟨56, true, (227903/1000000)⟩⟩, ⟨.polynomial 3, [47, 44, 46, 45, 11], ⟨126, true, (184859/1000000)⟩⟩, ⟨.polynomial 4, [65, 41, 62, 43, 21], ⟨358, true, (7247/50000)⟩⟩, ⟨.polynomial 5, [66, 39, 64, 40, 21], ⟨356, true, (202211/1000000)⟩⟩, ⟨.polynomial 6, [53, 34, 5, 43, 10], ⟨248, true, (140137/1000000)⟩⟩]
def state0 : List Endpoint := [⟨248, true, (140137/1000000)⟩, ⟨356, true, (202211/1000000)⟩, ⟨358, true, (7247/50000)⟩, ⟨126, true, (184859/1000000)⟩, ⟨56, true, (227903/1000000)⟩, ⟨456, false, (381653/1000000)⟩, ⟨245, true, (83957/250000)⟩, ⟨369, false, (82309/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [45, 35, 44, 37, 11], ⟨148, true, (49641/250000)⟩⟩, ⟨.polynomial 8, [46, 31, 40, 38, 11], ⟨149, true, (12061/100000)⟩⟩, ⟨.polynomial 9, [68, 30, 58, 43, 9], ⟨16, true, (25219/200000)⟩⟩, ⟨.polynomial 10, [48, 60, 2, 69, 47, 0, 12], ⟨46, true, (147939/1000000)⟩⟩, ⟨.polynomial 11, [10, 63, 41, 73, 55, 66, 16], ⟨47, true, (142051/1000000)⟩⟩, ⟨.polynomial 12, [71, 5, 62, 59, 70, 55, 30], ⟨368, true, (103113/1000000)⟩⟩, ⟨.polynomial 13, [32, 73, 61, 47, 62, 46, 14], ⟨67, true, (9889/100000)⟩⟩, ⟨.polynomial 14, [13, 48, 55, 52, 57, 49, 23], ⟨456, true, (1207/5000)⟩⟩]
def state1 : List Endpoint := [⟨456, true, (1207/5000)⟩, ⟨67, true, (9889/100000)⟩, ⟨368, true, (103113/1000000)⟩, ⟨47, true, (142051/1000000)⟩, ⟨46, true, (147939/1000000)⟩, ⟨16, true, (25219/200000)⟩, ⟨149, true, (12061/100000)⟩, ⟨148, true, (49641/250000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [53, 34, 6, 46, 51, 37, 16], ⟨467, true, (2632/15625)⟩⟩, ⟨.polynomial 16, [79, 5, 59], ⟨24, true, (333939/1000000)⟩⟩, ⟨.polynomial 17, [76, 3, 48], ⟨37, true, (28489/100000)⟩⟩, ⟨.polynomial 18, [77, 68, 5], ⟨38, true, (289113/1000000)⟩⟩, ⟨.polynomial 19, [7, 71, 45], ⟨14, true, (328051/1000000)⟩⟩, ⟨.polynomial 20, [66, 61, 14], ⟨235, true, (388211/1000000)⟩⟩, ⟨.polynomial 21, [64, 62, 6], ⟨245, true, (2137/5000)⟩⟩, ⟨.polynomial 22, [48, 6, 44], ⟨146, true, (22153/62500)⟩⟩]
def state2 : List Endpoint := [⟨146, true, (22153/62500)⟩, ⟨245, true, (2137/5000)⟩, ⟨235, true, (388211/1000000)⟩, ⟨14, true, (328051/1000000)⟩, ⟨38, true, (289113/1000000)⟩, ⟨37, true, (28489/100000)⟩, ⟨24, true, (333939/1000000)⟩, ⟨467, true, (2632/15625)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [41, 66, 12, 86, 4, 68, 60], ⟨368, true, (31343/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [40, 58, 14, 83, 78, 19, 48], ⟨568, true, (228899/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [40, 1, 75, 84, 81, 60, 49], ⟨156, true, (363299/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [38, 52, 78, 14, 79, 53, 49], ⟨579, true, (116759/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [38, 52, 79, 82, 90, 68, 23], ⟨267, true, (53541/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [39, 53, 80, 83, 17, 13, 5], ⟨467, true, (193927/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [39, 23, 70, 75, 91, 11, 84], ⟨67, true, (14787/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [38, 15, 71, 73, 94, 10, 86], ⟨16, true, (161981/1000000)⟩⟩]
def state3 : List Endpoint := [⟨16, true, (161981/1000000)⟩, ⟨67, true, (14787/125000)⟩, ⟨467, true, (193927/1000000)⟩, ⟨267, true, (53541/500000)⟩, ⟨579, true, (116759/1000000)⟩, ⟨156, true, (363299/1000000)⟩, ⟨568, true, (228899/1000000)⟩, ⟨368, true, (31343/250000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 2,3, false⟩, [39, 16, 72, 74, 78, 10], ⟨236, true, (6127/62500)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,5, true⟩, [40, 17, 73, 75, 42, 71], ⟨356, false, (446989/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,1, true⟩, [41, 18, 74, 76, 40, 63], ⟨146, false, (138891/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [0, 56, 5, 60, 17, 98, 97], ⟨27, true, (33333/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 4,6, false⟩, [1, 57, 6, 61, 1], ⟨467, false, (92391/250000)⟩⟩, ⟨.polynomial 23, [8, 58], ⟨124, true, (176733/250000)⟩⟩, ⟨.polynomial 24, [96, 7, 68], ⟨37, true, (38037/125000)⟩⟩, ⟨.polynomial 25, [97, 88, 14], ⟨38, true, (77843/250000)⟩⟩]
def state4 : List Endpoint := [⟨38, true, (77843/250000)⟩, ⟨37, true, (38037/125000)⟩, ⟨124, true, (176733/250000)⟩, ⟨467, false, (92391/250000)⟩, ⟨27, true, (33333/250000)⟩, ⟨146, false, (138891/250000)⟩, ⟨356, false, (446989/1000000)⟩, ⟨236, true, (6127/62500)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨38, true, (77843/250000)⟩, ⟨37, true, (38037/125000)⟩, ⟨124, true, (176733/250000)⟩, ⟨467, false, (92391/250000)⟩, ⟨27, true, (33333/250000)⟩, ⟨146, false, (138891/250000)⟩, ⟨356, false, (446989/1000000)⟩, ⟨236, true, (6127/62500)⟩, ⟨16, true, (161981/1000000)⟩, ⟨467, true, (193927/1000000)⟩, ⟨579, true, (116759/1000000)⟩, ⟨156, true, (363299/1000000)⟩, ⟨568, true, (228899/1000000)⟩, ⟨245, true, (2137/5000)⟩, ⟨148, true, (49641/250000)⟩, ⟨356, true, (202211/1000000)⟩, ⟨56, true, (227903/1000000)⟩, ⟨456, false, (381653/1000000)⟩, ⟨138, false, (59393680647/100000000000)⟩, ⟨135, false, (208303/250000)⟩, ⟨345, false, (22645922537/62500000000)⟩, ⟨125, false, (193675402699/250000000000)⟩, ⟨249, false, (872261/1000000)⟩, ⟨124, false, (431859228107/500000000000)⟩, ⟨245, false, (283826421109/500000000000)⟩, ⟨123, false, (306240890989/500000000000)⟩, ⟨235, false, (705473/1000000)⟩, ⟨15, false, (151654374241/250000000000)⟩, ⟨14, false, (728047/1000000)⟩, ⟨45, false, (281467110309/500000000000)⟩, ⟨38, false, (119042037347/250000000000)⟩, ⟨13, false, (151654374241/250000000000)⟩, ⟨34, false, (19016522197/25000000000)⟩, ⟨24, false, (28378745837/50000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (88943497831/250000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (38369800971/250000000000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (79231127053/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (77517936607/125000000000)⟩, ⟨345, true, (41697/250000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (54293069107/125000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (5869595277/62500000000)⟩, ⟨234, true, (13134847331/62500000000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (48175613463/100000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (85641201031/125000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13, 14, 17, 31, 33, 36, 37, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 69, 70, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 84, 86, 87, 89, 90, 91, 93, 94, 95, 96, 98, 100, 102, 103] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 26, [63, 58, 10], ⟨59, true, (302759/1000000)⟩⟩, ⟨.polynomial 27, [8, 54, 16], ⟨235, true, (393243/1000000)⟩⟩, ⟨.polynomial 28, [55, 54, 14], ⟨258, true, (414899/1000000)⟩⟩, ⟨.polynomial 29, [44, 12, 40], ⟨146, true, (379927/1000000)⟩⟩, ⟨.polynomial 30, [61, 57, 2, 59, 28], ⟨236, true, (12357/125000)⟩⟩, ⟨.polynomial 3, [7, 58, 60, 59, 29], ⟨126, true, (93489/500000)⟩⟩, ⟨.polynomial 4, [73, 55, 6, 57, 38], ⟨358, true, (152039/1000000)⟩⟩, ⟨.polynomial 6, [64, 50, 20, 56, 27], ⟨248, true, (163641/1000000)⟩⟩]
def state5 : List Endpoint := [⟨248, true, (163641/1000000)⟩, ⟨358, true, (152039/1000000)⟩, ⟨126, true, (93489/500000)⟩, ⟨236, true, (12357/125000)⟩, ⟨146, true, (379927/1000000)⟩, ⟨258, true, (414899/1000000)⟩, ⟨235, true, (393243/1000000)⟩, ⟨59, true, (302759/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 10, [58, 67, 22, 74, 57, 16, 26], ⟨46, true, (76779/500000)⟩⟩, ⟨.polynomial 11, [22, 70, 53, 13, 11, 72, 30], ⟨47, true, (162587/1000000)⟩⟩, ⟨.polynomial 31, [58, 65, 21, 67, 57, 23, 33], ⟨356, true, (40533/200000)⟩⟩, ⟨.polynomial 14, [24, 58, 64, 61, 66, 59, 36], ⟨456, true, (31913/125000)⟩⟩, ⟨.polynomial 16, [80, 3, 67], ⟨24, true, (169779/500000)⟩⟩, ⟨.polynomial 19, [3, 74, 54], ⟨14, true, (348587/1000000)⟩⟩, ⟨.polynomial 20, [9, 67, 3], ⟨235, true, (394521/1000000)⟩⟩, ⟨.polynomial 21, [70, 68, 3], ⟨245, true, (55163/125000)⟩⟩]
def state6 : List Endpoint := [⟨245, true, (55163/125000)⟩, ⟨235, true, (394521/1000000)⟩, ⟨14, true, (348587/1000000)⟩, ⟨24, true, (169779/500000)⟩, ⟨456, true, (31913/125000)⟩, ⟨356, true, (40533/200000)⟩, ⟨47, true, (162587/1000000)⟩, ⟨46, true, (76779/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 32, [4, 19], ⟨457, true, (81537/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [50, 72, 8, 85, 17, 73, 66], ⟨368, true, (32257/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [49, 65, 26, 84, 80, 11, 57], ⟨568, true, (116911/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [47, 60, 80, 9, 18, 61, 57], ⟨579, true, (59897/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [47, 60, 81, 83, 88, 73, 14], ⟨267, true, (107407/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [48, 61, 82, 84, 12, 9, 17], ⟨467, true, (203861/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [48, 11, 75, 17, 26, 23, 85], ⟨67, true, (3311/25000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [47, 11, 76, 78, 92, 9, 87], ⟨16, true, (82673/500000)⟩⟩]
def state7 : List Endpoint := [⟨16, true, (82673/500000)⟩, ⟨67, true, (3311/25000)⟩, ⟨467, true, (203861/1000000)⟩, ⟨267, true, (107407/1000000)⟩, ⟨579, true, (59897/500000)⟩, ⟨568, true, (116911/500000)⟩, ⟨368, true, (32257/250000)⟩, ⟨457, true, (81537/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 2,3, false⟩, [48, 12, 77, 79, 81, 9], ⟨236, true, (49533/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,8, false⟩, [49, 13, 78, 80, 17, 22], ⟨268, true, (94783/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [31, 63, 4, 67, 13, 95, 94], ⟨27, true, (134273/1000000)⟩⟩, ⟨.polynomial 33, [11, 60], ⟨45, true, (54769/200000)⟩⟩, ⟨.polynomial 23, [7, 65], ⟨124, true, (707257/1000000)⟩⟩, ⟨.polynomial 34, [95, 5, 76], ⟨13, true, (175673/500000)⟩⟩, ⟨.polynomial 24, [96, 7, 75], ⟨37, true, (7961/25000)⟩⟩, ⟨.polynomial 25, [97, 90, 13], ⟨38, true, (78757/250000)⟩⟩]
def state8 : List Endpoint := [⟨38, true, (78757/250000)⟩, ⟨37, true, (7961/25000)⟩, ⟨13, true, (175673/500000)⟩, ⟨124, true, (707257/1000000)⟩, ⟨45, true, (54769/200000)⟩, ⟨27, true, (134273/1000000)⟩, ⟨268, true, (94783/1000000)⟩, ⟨236, true, (49533/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 26, [95, 90, 12], ⟨59, true, (152897/500000)⟩⟩, ⟨.polynomial 27, [8, 86, 22], ⟨235, true, (394731/1000000)⟩⟩, ⟨.polynomial 28, [87, 8, 15], ⟨258, true, (84321/200000)⟩⟩, ⟨.polynomial 29, [76, 13, 72], ⟨146, true, (389861/1000000)⟩⟩, ⟨.polynomial 30, [93, 89, 2, 91, 60], ⟨236, true, (991/10000)⟩⟩, ⟨.polynomial 3, [8, 90, 92, 91, 61], ⟨126, true, (187031/1000000)⟩⟩, ⟨.polynomial 35, [93, 3, 30, 91, 62], ⟨268, true, (47941/500000)⟩⟩, ⟨.polynomial 4, [106, 88, 7, 90, 71], ⟨358, true, (3821/25000)⟩⟩]
def state9 : List Endpoint := [⟨358, true, (3821/25000)⟩, ⟨268, true, (47941/500000)⟩, ⟨126, true, (187031/1000000)⟩, ⟨236, true, (991/10000)⟩, ⟨146, true, (389861/1000000)⟩, ⟨258, true, (84321/200000)⟩, ⟨235, true, (394731/1000000)⟩, ⟨59, true, (152897/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨358, true, (3821/25000)⟩, ⟨268, true, (47941/500000)⟩, ⟨126, true, (187031/1000000)⟩, ⟨236, true, (991/10000)⟩, ⟨146, true, (389861/1000000)⟩, ⟨59, true, (152897/500000)⟩, ⟨38, true, (78757/250000)⟩, ⟨37, true, (7961/25000)⟩, ⟨13, true, (175673/500000)⟩, ⟨45, true, (54769/200000)⟩, ⟨27, true, (134273/1000000)⟩, ⟨16, true, (82673/500000)⟩, ⟨568, true, (116911/500000)⟩, ⟨457, true, (81537/500000)⟩, ⟨245, true, (55163/125000)⟩, ⟨467, false, (92391/250000)⟩, ⟨146, false, (138891/250000)⟩, ⟨356, false, (446989/1000000)⟩, ⟨156, true, (363299/1000000)⟩, ⟨148, true, (49641/250000)⟩, ⟨56, true, (227903/1000000)⟩, ⟨456, false, (381653/1000000)⟩, ⟨138, false, (59393680647/100000000000)⟩, ⟨135, false, (208303/250000)⟩, ⟨345, false, (22645922537/62500000000)⟩, ⟨249, false, (872261/1000000)⟩, ⟨124, false, (431859228107/500000000000)⟩, ⟨245, false, (283826421109/500000000000)⟩, ⟨123, false, (306240890989/500000000000)⟩, ⟨235, false, (705473/1000000)⟩, ⟨15, false, (151654374241/250000000000)⟩, ⟨14, false, (728047/1000000)⟩, ⟨45, false, (281467110309/500000000000)⟩, ⟨38, false, (119042037347/250000000000)⟩, ⟨13, false, (151654374241/250000000000)⟩, ⟨34, false, (19016522197/25000000000)⟩, ⟨24, false, (28378745837/50000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (88943497831/250000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (79231127053/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (77517936607/125000000000)⟩, ⟨345, true, (41697/250000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (54293069107/125000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (5869595277/62500000000)⟩, ⟨234, true, (13134847331/62500000000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (48175613463/100000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (85641201031/125000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 7, 8, 9, 10, 12, 13, 16, 21, 23, 24, 43, 45, 46, 51, 54, 56, 57, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.polynomial 6, [58, 46, 14, 51, 24], ⟨248, true, (167209/1000000)⟩⟩, ⟨.polynomial 10, [53, 61, 20, 68, 52, 12, 23], ⟨46, true, (30817/200000)⟩⟩, ⟨.polynomial 31, [52, 58, 20, 60, 51, 16, 28], ⟨356, true, (102081/500000)⟩⟩, ⟨.polynomial 36, [12, 51, 16, 11, 67, 55, 26], ⟨47, true, (42137/250000)⟩⟩, ⟨.polynomial 14, [18, 53, 58, 56, 60, 54, 32], ⟨456, true, (51483/200000)⟩⟩, ⟨.polynomial 16, [74, 3, 61], ⟨24, true, (68017/200000)⟩⟩, ⟨.polynomial 19, [2, 68, 50], ⟨14, true, (88637/250000)⟩⟩, ⟨.polynomial 20, [10, 61, 4], ⟨235, true, (198131/500000)⟩⟩]
def state10 : List Endpoint := [⟨235, true, (198131/500000)⟩, ⟨14, true, (88637/250000)⟩, ⟨24, true, (68017/200000)⟩, ⟨456, true, (51483/200000)⟩, ⟨47, true, (42137/250000)⟩, ⟨356, true, (102081/500000)⟩, ⟨46, true, (30817/200000)⟩, ⟨248, true, (167209/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 21, [64, 62, 3], ⟨245, true, (88683/200000)⟩⟩, ⟨.polynomial 37, [63, 10, 21], ⟨258, true, (26419/62500)⟩⟩, ⟨.polynomial 32, [5, 25], ⟨457, true, (82211/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [47, 67, 9, 80, 17, 68, 62], ⟨368, true, (32407/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [46, 61, 23, 79, 75, 12, 54], ⟨568, true, (234377/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [44, 57, 75, 9, 18, 58, 54], ⟨579, true, (60091/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [44, 57, 76, 78, 83, 68, 16], ⟨267, true, (21483/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [45, 58, 77, 79, 13, 10, 19], ⟨467, true, (206073/1000000)⟩⟩]
def state11 : List Endpoint := [⟨467, true, (206073/1000000)⟩, ⟨267, true, (21483/200000)⟩, ⟨579, true, (60091/500000)⟩, ⟨568, true, (234377/1000000)⟩, ⟨368, true, (32407/250000)⟩, ⟨457, true, (82211/500000)⟩, ⟨258, true, (26419/62500)⟩, ⟨245, true, (88683/200000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [45, 13, 70, 19, 26, 23, 80], ⟨67, true, (134663/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [44, 12, 71, 73, 87, 10, 82], ⟨16, true, (83161/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,3, false⟩, [45, 13, 72, 74, 76, 10], ⟨236, true, (99351/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,8, false⟩, [46, 14, 73, 75, 18, 9], ⟨268, true, (48323/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [36, 60, 4, 64, 14, 90, 89], ⟨27, true, (134361/1000000)⟩⟩, ⟨.polynomial 33, [12, 57], ⟨45, true, (55031/200000)⟩⟩, ⟨.polynomial 23, [7, 62], ⟨124, true, (141453/200000)⟩⟩, ⟨.polynomial 34, [90, 5, 72], ⟨13, true, (176161/500000)⟩⟩]
def state12 : List Endpoint := [⟨13, true, (176161/500000)⟩, ⟨124, true, (141453/200000)⟩, ⟨45, true, (55031/200000)⟩, ⟨27, true, (134361/1000000)⟩, ⟨268, true, (48323/500000)⟩, ⟨236, true, (99351/1000000)⟩, ⟨16, true, (83161/500000)⟩, ⟨67, true, (134663/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 24, [91, 7, 71], ⟨37, true, (320663/1000000)⟩⟩, ⟨.polynomial 25, [92, 85, 13], ⟨38, true, (78907/250000)⟩⟩, ⟨.polynomial 26, [90, 85, 12], ⟨59, true, (153091/500000)⟩⟩, ⟨.polynomial 27, [8, 81, 24], ⟨235, true, (396513/1000000)⟩⟩, ⟨.polynomial 28, [82, 8, 15], ⟨258, true, (424023/1000000)⟩⟩, ⟨.polynomial 29, [73, 13, 69], ⟨146, true, (392073/1000000)⟩⟩, ⟨.polynomial 38, [24, 85, 100, 21, 56], ⟨25, true, (43753/200000)⟩⟩, ⟨.polynomial 30, [89, 85, 3, 87, 58], ⟨236, true, (1553/15625)⟩⟩]
def state13 : List Endpoint := [⟨236, true, (1553/15625)⟩, ⟨25, true, (43753/200000)⟩, ⟨146, true, (392073/1000000)⟩, ⟨258, true, (424023/1000000)⟩, ⟨235, true, (396513/1000000)⟩, ⟨59, true, (153091/500000)⟩, ⟨38, true, (78907/250000)⟩, ⟨37, true, (320663/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨236, true, (1553/15625)⟩, ⟨25, true, (43753/200000)⟩, ⟨146, true, (392073/1000000)⟩, ⟨258, true, (424023/1000000)⟩, ⟨59, true, (153091/500000)⟩, ⟨38, true, (78907/250000)⟩, ⟨37, true, (320663/1000000)⟩, ⟨13, true, (176161/500000)⟩, ⟨124, true, (141453/200000)⟩, ⟨45, true, (55031/200000)⟩, ⟨27, true, (134361/1000000)⟩, ⟨16, true, (83161/500000)⟩, ⟨568, true, (234377/1000000)⟩, ⟨457, true, (82211/500000)⟩, ⟨245, true, (88683/200000)⟩, ⟨46, true, (30817/200000)⟩, ⟨248, true, (167209/1000000)⟩, ⟨467, false, (92391/250000)⟩, ⟨146, false, (138891/250000)⟩, ⟨356, false, (446989/1000000)⟩, ⟨156, true, (363299/1000000)⟩, ⟨148, true, (49641/250000)⟩, ⟨56, true, (227903/1000000)⟩, ⟨456, false, (381653/1000000)⟩, ⟨138, false, (59393680647/100000000000)⟩, ⟨135, false, (208303/250000)⟩, ⟨345, false, (22645922537/62500000000)⟩, ⟨249, false, (872261/1000000)⟩, ⟨124, false, (431859228107/500000000000)⟩, ⟨245, false, (283826421109/500000000000)⟩, ⟨123, false, (306240890989/500000000000)⟩, ⟨235, false, (705473/1000000)⟩, ⟨15, false, (151654374241/250000000000)⟩, ⟨14, false, (728047/1000000)⟩, ⟨45, false, (281467110309/500000000000)⟩, ⟨38, false, (119042037347/250000000000)⟩, ⟨13, false, (151654374241/250000000000)⟩, ⟨34, false, (19016522197/25000000000)⟩, ⟨24, false, (28378745837/50000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (88943497831/250000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (79231127053/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (77517936607/125000000000)⟩, ⟨345, true, (41697/250000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (54293069107/125000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (5869595277/62500000000)⟩, ⟨234, true, (13134847331/62500000000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (48175613463/100000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (85641201031/125000000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 14, 19, 21, 23, 30, 31, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 102] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 3, [8, 56, 58, 57, 29], ⟨126, true, (23379/125000)⟩⟩, ⟨.polynomial 35, [59, 4, 17, 57, 30], ⟨268, true, (96863/1000000)⟩⟩, ⟨.polynomial 4, [71, 55, 7, 57, 39], ⟨358, true, (38243/250000)⟩⟩, ⟨.polynomial 6, [63, 51, 17, 56, 29], ⟨248, true, (167751/1000000)⟩⟩, ⟨.polynomial 39, [5, 51, 8, 18, 38], ⟨259, true, (69329/250000)⟩⟩, ⟨.polynomial 40, [20, 61, 27, 63, 28], ⟨26, true, (93081/1000000)⟩⟩, ⟨.polynomial 10, [60, 68, 27, 74, 59, 17, 30], ⟨46, true, (77119/500000)⟩⟩, ⟨.polynomial 31, [59, 65, 27, 67, 58, 21, 35], ⟨356, true, (20439/100000)⟩⟩]
def state14 : List Endpoint := [⟨356, true, (20439/100000)⟩, ⟨46, true, (77119/500000)⟩, ⟨26, true, (93081/1000000)⟩, ⟨259, true, (69329/250000)⟩, ⟨248, true, (167751/1000000)⟩, ⟨358, true, (38243/250000)⟩, ⟨268, true, (96863/1000000)⟩, ⟨126, true, (23379/125000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 36, [17, 58, 21, 15, 74, 62, 33], ⟨47, true, (33891/200000)⟩⟩, ⟨.polynomial 14, [23, 60, 65, 63, 67, 61, 39], ⟨456, true, (32217/125000)⟩⟩, ⟨.polynomial 41, [24, 52, 66, 56, 68, 55, 33], ⟨127, true, (153373/1000000)⟩⟩, ⟨.polynomial 42, [25, 51, 58, 0, 6, 57, 38], ⟨157, true, (23299/250000)⟩⟩, ⟨.polynomial 16, [6, 5, 70], ⟨24, true, (340319/1000000)⟩⟩, ⟨.polynomial 19, [4, 77, 59], ⟨14, true, (71091/200000)⟩⟩, ⟨.polynomial 43, [80, 78, 2], ⟨15, true, (69799/250000)⟩⟩, ⟨.polynomial 20, [15, 71, 7], ⟨235, true, (198391/500000)⟩⟩]
def state15 : List Endpoint := [⟨235, true, (198391/500000)⟩, ⟨15, true, (69799/250000)⟩, ⟨14, true, (71091/200000)⟩, ⟨24, true, (340319/1000000)⟩, ⟨157, true, (23299/250000)⟩, ⟨127, true, (153373/1000000)⟩, ⟨456, true, (32217/125000)⟩, ⟨47, true, (33891/200000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 21, [74, 72, 6], ⟨245, true, (55467/125000)⟩⟩, ⟨.polynomial 37, [73, 15, 29], ⟨258, true, (5303/12500)⟩⟩, ⟨.polynomial 32, [8, 35], ⟨457, true, (164627/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [57, 77, 12, 13, 24, 78, 72], ⟨368, true, (64863/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [56, 71, 31, 88, 85, 17, 64], ⟨568, true, (234469/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [56, 1, 83, 89, 6, 73, 65], ⟨156, true, (363419/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [55, 68, 86, 13, 26, 69, 65], ⟨579, true, (120231/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [55, 11, 87, 89, 17, 79, 22], ⟨267, true, (26857/250000)⟩⟩]
def state16 : List Endpoint := [⟨267, true, (26857/250000)⟩, ⟨579, true, (120231/1000000)⟩, ⟨156, true, (363419/1000000)⟩, ⟨568, true, (234469/1000000)⟩, ⟨368, true, (64863/500000)⟩, ⟨457, true, (164627/1000000)⟩, ⟨258, true, (5303/12500)⟩, ⟨245, true, (55467/125000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [56, 12, 88, 90, 17, 14, 26], ⟨467, true, (206567/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [56, 17, 81, 25, 35, 31, 91], ⟨67, true, (26999/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [55, 16, 82, 84, 96, 12, 11], ⟨16, true, (166503/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,3, false⟩, [56, 17, 83, 85, 87, 11], ⟨236, true, (24859/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,8, false⟩, [57, 18, 84, 86, 24, 10], ⟨268, true, (96987/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [47, 71, 4, 75, 16, 99, 23], ⟨27, true, (67207/500000)⟩⟩, ⟨.polynomial 33, [13, 68], ⟨45, true, (137677/500000)⟩⟩, ⟨.polynomial 23, [7, 73], ⟨124, true, (353639/500000)⟩⟩]
def state17 : List Endpoint := [⟨124, true, (353639/500000)⟩, ⟨45, true, (137677/500000)⟩, ⟨27, true, (67207/500000)⟩, ⟨268, true, (96987/1000000)⟩, ⟨236, true, (24859/250000)⟩, ⟨16, true, (166503/1000000)⟩, ⟨67, true, (26999/200000)⟩, ⟨467, true, (206567/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨124, true, (353639/500000)⟩, ⟨45, true, (137677/500000)⟩, ⟨27, true, (67207/500000)⟩, ⟨268, true, (96987/1000000)⟩, ⟨236, true, (24859/250000)⟩, ⟨16, true, (166503/1000000)⟩, ⟨67, true, (26999/200000)⟩, ⟨467, true, (206567/1000000)⟩, ⟨579, true, (120231/1000000)⟩, ⟨156, true, (363419/1000000)⟩, ⟨568, true, (234469/1000000)⟩, ⟨368, true, (64863/500000)⟩, ⟨457, true, (164627/1000000)⟩, ⟨245, true, (55467/125000)⟩, ⟨24, true, (340319/1000000)⟩, ⟨157, true, (23299/250000)⟩, ⟨356, true, (20439/100000)⟩, ⟨46, true, (77119/500000)⟩, ⟨248, true, (167751/1000000)⟩, ⟨467, false, (92391/250000)⟩, ⟨146, false, (138891/250000)⟩, ⟨356, false, (446989/1000000)⟩, ⟨148, true, (49641/250000)⟩, ⟨56, true, (227903/1000000)⟩, ⟨456, false, (381653/1000000)⟩, ⟨138, false, (59393680647/100000000000)⟩, ⟨135, false, (208303/250000)⟩, ⟨345, false, (22645922537/62500000000)⟩, ⟨249, false, (872261/1000000)⟩, ⟨124, false, (431859228107/500000000000)⟩, ⟨245, false, (283826421109/500000000000)⟩, ⟨123, false, (306240890989/500000000000)⟩, ⟨235, false, (705473/1000000)⟩, ⟨15, false, (151654374241/250000000000)⟩, ⟨14, false, (728047/1000000)⟩, ⟨45, false, (281467110309/500000000000)⟩, ⟨38, false, (119042037347/250000000000)⟩, ⟨13, false, (151654374241/250000000000)⟩, ⟨34, false, (19016522197/25000000000)⟩, ⟨24, false, (28378745837/50000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (88943497831/250000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (79231127053/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (77517936607/125000000000)⟩, ⟨345, true, (41697/250000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (54293069107/125000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (5869595277/62500000000)⟩, ⟨234, true, (13134847331/62500000000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (48175613463/100000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (85641201031/125000000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 15, 19, 20, 24, 25, 28, 49, 50, 51, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 34, [68, 5, 51], ⟨13, true, (352503/1000000)⟩⟩, ⟨.polynomial 24, [69, 7, 50], ⟨37, true, (64199/200000)⟩⟩, ⟨.polynomial 25, [70, 64, 13], ⟨38, true, (157863/500000)⟩⟩, ⟨.polynomial 26, [69, 64, 11], ⟨59, true, (306231/1000000)⟩⟩, ⟨.polynomial 27, [8, 60, 20], ⟨235, true, (198413/500000)⟩⟩, ⟨.polynomial 28, [61, 8, 15], ⟨258, true, (53057/125000)⟩⟩, ⟨.polynomial 29, [52, 13, 49], ⟨146, true, (392567/1000000)⟩⟩, ⟨.polynomial 38, [21, 64, 77, 20, 36], ⟨25, true, (218917/1000000)⟩⟩]
def state18 : List Endpoint := [⟨25, true, (218917/1000000)⟩, ⟨146, true, (392567/1000000)⟩, ⟨258, true, (53057/125000)⟩, ⟨235, true, (198413/500000)⟩, ⟨59, true, (306231/1000000)⟩, ⟨38, true, (157863/500000)⟩, ⟨37, true, (64199/200000)⟩, ⟨13, true, (352503/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 30, [68, 64, 3, 66, 38], ⟨236, true, (99443/1000000)⟩⟩, ⟨.polynomial 3, [9, 65, 67, 66, 39], ⟨126, true, (93517/500000)⟩⟩, ⟨.polynomial 35, [68, 4, 28, 66, 40], ⟨268, true, (48511/500000)⟩⟩, ⟨.polynomial 4, [80, 64, 8, 66, 49], ⟨358, true, (152993/1000000)⟩⟩, ⟨.polynomial 6, [72, 60, 25, 65, 39], ⟨248, true, (83917/500000)⟩⟩, ⟨.polynomial 39, [5, 60, 9, 26, 48], ⟨259, true, (138777/500000)⟩⟩, ⟨.polynomial 40, [31, 70, 37, 72, 38], ⟨26, true, (46559/500000)⟩⟩, ⟨.polynomial 10, [69, 77, 37, 83, 68, 20, 40], ⟨46, true, (77133/500000)⟩⟩]
def state19 : List Endpoint := [⟨46, true, (77133/500000)⟩, ⟨26, true, (46559/500000)⟩, ⟨259, true, (138777/500000)⟩, ⟨248, true, (83917/500000)⟩, ⟨358, true, (152993/1000000)⟩, ⟨268, true, (48511/500000)⟩, ⟨126, true, (93517/500000)⟩, ⟨236, true, (99443/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 31, [68, 74, 25, 76, 67, 29, 45], ⟨356, true, (204453/1000000)⟩⟩, ⟨.polynomial 36, [18, 67, 29, 16, 83, 71, 43], ⟨47, true, (106/625)⟩⟩, ⟨.polynomial 14, [31, 69, 74, 72, 76, 70, 49], ⟨456, true, (51557/200000)⟩⟩, ⟨.polynomial 41, [32, 62, 75, 65, 77, 34, 43], ⟨127, true, (153499/1000000)⟩⟩, ⟨.polynomial 42, [33, 61, 67, 0, 6, 66, 48], ⟨157, true, (93269/1000000)⟩⟩, ⟨.polynomial 16, [6, 5, 79], ⟨24, true, (10637/31250)⟩⟩, ⟨.polynomial 19, [4, 86, 68], ⟨14, true, (889/2500)⟩⟩, ⟨.polynomial 43, [89, 87, 2], ⟨15, true, (279269/1000000)⟩⟩]
def state20 : List Endpoint := [⟨15, true, (279269/1000000)⟩, ⟨14, true, (889/2500)⟩, ⟨24, true, (10637/31250)⟩, ⟨157, true, (93269/1000000)⟩, ⟨127, true, (153499/1000000)⟩, ⟨456, true, (51557/200000)⟩, ⟨47, true, (106/625)⟩, ⟨356, true, (204453/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 20, [15, 80, 7], ⟨235, true, (12403/31250)⟩⟩, ⟨.polynomial 21, [83, 81, 6], ⟨245, true, (88757/200000)⟩⟩, ⟨.polynomial 37, [82, 15, 36], ⟨258, true, (424491/1000000)⟩⟩, ⟨.polynomial 32, [8, 46], ⟨457, true, (82329/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [67, 86, 12, 13, 25, 87, 81], ⟨368, true, (129743/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [66, 80, 34, 97, 94, 17, 74], ⟨568, true, (234483/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [66, 1, 92, 98, 6, 82, 75], ⟨156, true, (363463/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [65, 77, 95, 13, 27, 78, 75], ⟨579, true, (120237/1000000)⟩⟩]
def state21 : List Endpoint := [⟨579, true, (120237/1000000)⟩, ⟨156, true, (363463/1000000)⟩, ⟨568, true, (234483/1000000)⟩, ⟨368, true, (129743/1000000)⟩, ⟨457, true, (82329/500000)⟩, ⟨258, true, (424491/1000000)⟩, ⟨245, true, (88757/200000)⟩, ⟨235, true, (12403/31250)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [65, 11, 96, 98, 17, 88, 22], ⟨267, true, (53717/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [66, 12, 97, 99, 17, 14, 26], ⟨467, true, (20667/100000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [66, 17, 90, 25, 36, 32, 100], ⟨67, true, (135057/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [65, 16, 91, 93, 105, 12, 11], ⟨16, true, (166539/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,3, false⟩, [66, 17, 92, 94, 96, 11], ⟨236, true, (19891/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,8, false⟩, [67, 18, 93, 95, 24, 10], ⟨268, true, (48521/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [58, 81, 4, 84, 16, 108, 23], ⟨27, true, (134431/1000000)⟩⟩, ⟨.polynomial 33, [13, 78], ⟨45, true, (34423/125000)⟩⟩]
def state22 : List Endpoint := [⟨45, true, (34423/125000)⟩, ⟨27, true, (134431/1000000)⟩, ⟨268, true, (48521/500000)⟩, ⟨236, true, (19891/200000)⟩, ⟨16, true, (166539/1000000)⟩, ⟨67, true, (135057/1000000)⟩, ⟨467, true, (20667/100000)⟩, ⟨267, true, (53717/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨45, true, (34423/125000)⟩, ⟨27, true, (134431/1000000)⟩, ⟨268, true, (48521/500000)⟩, ⟨236, true, (19891/200000)⟩, ⟨16, true, (166539/1000000)⟩, ⟨67, true, (135057/1000000)⟩, ⟨467, true, (20667/100000)⟩, ⟨267, true, (53717/500000)⟩, ⟨579, true, (120237/1000000)⟩, ⟨156, true, (363463/1000000)⟩, ⟨568, true, (234483/1000000)⟩, ⟨368, true, (129743/1000000)⟩, ⟨457, true, (82329/500000)⟩, ⟨245, true, (88757/200000)⟩, ⟨24, true, (10637/31250)⟩, ⟨157, true, (93269/1000000)⟩, ⟨356, true, (204453/1000000)⟩, ⟨46, true, (77133/500000)⟩, ⟨248, true, (83917/500000)⟩, ⟨467, false, (92391/250000)⟩, ⟨146, false, (138891/250000)⟩, ⟨356, false, (446989/1000000)⟩, ⟨148, true, (49641/250000)⟩, ⟨56, true, (227903/1000000)⟩, ⟨456, false, (381653/1000000)⟩, ⟨138, false, (59393680647/100000000000)⟩, ⟨135, false, (208303/250000)⟩, ⟨345, false, (22645922537/62500000000)⟩, ⟨249, false, (872261/1000000)⟩, ⟨124, false, (431859228107/500000000000)⟩, ⟨245, false, (283826421109/500000000000)⟩, ⟨123, false, (306240890989/500000000000)⟩, ⟨235, false, (705473/1000000)⟩, ⟨15, false, (151654374241/250000000000)⟩, ⟨14, false, (728047/1000000)⟩, ⟨45, false, (281467110309/500000000000)⟩, ⟨38, false, (119042037347/250000000000)⟩, ⟨13, false, (151654374241/250000000000)⟩, ⟨34, false, (19016522197/25000000000)⟩, ⟨24, false, (28378745837/50000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (88943497831/250000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (79231127053/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (77517936607/125000000000)⟩, ⟨345, true, (41697/250000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (54293069107/125000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (5869595277/62500000000)⟩, ⟨234, true, (13134847331/62500000000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (48175613463/100000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (85641201031/125000000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 18, 19, 23, 24, 27, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 23, [7, 43], ⟨124, true, (176821/250000)⟩⟩, ⟨.polynomial 34, [69, 5, 52], ⟨13, true, (352539/1000000)⟩⟩, ⟨.polynomial 24, [70, 7, 51], ⟨37, true, (321057/1000000)⟩⟩, ⟨.polynomial 25, [71, 65, 14], ⟨38, true, (315743/1000000)⟩⟩, ⟨.polynomial 26, [70, 65, 12], ⟨59, true, (306237/1000000)⟩⟩, ⟨.polynomial 27, [8, 61, 21], ⟨235, true, (99227/250000)⟩⟩, ⟨.polynomial 28, [62, 8, 16], ⟨258, true, (16981/40000)⟩⟩, ⟨.polynomial 29, [53, 13, 50], ⟨146, true, (39267/100000)⟩⟩]
def state23 : List Endpoint := [⟨146, true, (39267/100000)⟩, ⟨258, true, (16981/40000)⟩, ⟨235, true, (99227/250000)⟩, ⟨59, true, (306237/1000000)⟩, ⟨38, true, (315743/1000000)⟩, ⟨37, true, (321057/1000000)⟩, ⟨13, true, (352539/1000000)⟩, ⟨124, true, (176821/250000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 38, [22, 65, 78, 21, 37], ⟨25, true, (43791/200000)⟩⟩, ⟨.polynomial 30, [69, 65, 3, 67, 39], ⟨236, true, (99457/1000000)⟩⟩, ⟨.polynomial 3, [9, 66, 68, 67, 40], ⟨126, true, (37407/200000)⟩⟩, ⟨.polynomial 35, [69, 4, 29, 67, 41], ⟨268, true, (97047/1000000)⟩⟩, ⟨.polynomial 4, [81, 65, 8, 67, 50], ⟨358, true, (152997/1000000)⟩⟩, ⟨.polynomial 6, [73, 61, 26, 66, 40], ⟨248, true, (83923/500000)⟩⟩, ⟨.polynomial 39, [5, 61, 9, 27, 49], ⟨259, true, (34699/125000)⟩⟩, ⟨.polynomial 40, [32, 71, 38, 73, 39], ⟨26, true, (149/1600)⟩⟩]
def state24 : List Endpoint := [⟨26, true, (149/1600)⟩, ⟨259, true, (34699/125000)⟩, ⟨248, true, (83923/500000)⟩, ⟨358, true, (152997/1000000)⟩, ⟨268, true, (97047/1000000)⟩, ⟨126, true, (37407/200000)⟩, ⟨236, true, (99457/1000000)⟩, ⟨25, true, (43791/200000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 10, [70, 78, 38, 84, 69, 20, 41], ⟨46, true, (4821/31250)⟩⟩, ⟨.polynomial 31, [69, 75, 26, 77, 68, 30, 46], ⟨356, true, (204469/1000000)⟩⟩, ⟨.polynomial 36, [18, 68, 30, 16, 84, 72, 44], ⟨47, true, (169623/1000000)⟩⟩, ⟨.polynomial 14, [32, 70, 75, 73, 77, 71, 50], ⟨456, true, (4028/15625)⟩⟩, ⟨.polynomial 41, [33, 63, 76, 66, 78, 35, 44], ⟨127, true, (153529/1000000)⟩⟩, ⟨.polynomial 42, [34, 62, 68, 0, 6, 67, 49], ⟨157, true, (46641/500000)⟩⟩, ⟨.polynomial 16, [6, 5, 80], ⟨24, true, (340397/1000000)⟩⟩, ⟨.polynomial 19, [4, 87, 69], ⟨14, true, (355623/1000000)⟩⟩]
def state25 : List Endpoint := [⟨14, true, (355623/1000000)⟩, ⟨24, true, (340397/1000000)⟩, ⟨157, true, (46641/500000)⟩, ⟨127, true, (153529/1000000)⟩, ⟨456, true, (4028/15625)⟩, ⟨47, true, (169623/1000000)⟩, ⟨356, true, (204469/1000000)⟩, ⟨46, true, (4821/31250)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 43, [90, 88, 2], ⟨15, true, (139641/500000)⟩⟩, ⟨.polynomial 20, [15, 81, 7], ⟨235, true, (198463/500000)⟩⟩, ⟨.polynomial 21, [84, 82, 6], ⟨245, true, (27737/62500)⟩⟩, ⟨.polynomial 37, [83, 15, 37], ⟨258, true, (42453/100000)⟩⟩, ⟨.polynomial 32, [8, 47], ⟨457, true, (164663/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [68, 87, 12, 13, 25, 88, 82], ⟨368, true, (25949/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [67, 81, 34, 98, 95, 17, 75], ⟨568, true, (117243/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [67, 1, 93, 99, 6, 83, 76], ⟨156, true, (363471/1000000)⟩⟩]
def state26 : List Endpoint := [⟨156, true, (363471/1000000)⟩, ⟨568, true, (117243/500000)⟩, ⟨368, true, (25949/200000)⟩, ⟨457, true, (164663/1000000)⟩, ⟨258, true, (42453/100000)⟩, ⟨245, true, (27737/62500)⟩, ⟨235, true, (198463/500000)⟩, ⟨15, true, (139641/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [66, 78, 96, 13, 27, 79, 76], ⟨579, true, (60119/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [66, 11, 97, 99, 17, 89, 22], ⟨267, true, (21487/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [67, 12, 98, 100, 17, 14, 26], ⟨467, true, (206691/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [67, 17, 91, 25, 36, 32, 101], ⟨67, true, (135071/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [66, 16, 92, 94, 106, 12, 11], ⟨16, true, (33309/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,3, false⟩, [67, 17, 93, 95, 97, 11], ⟨236, true, (4973/50000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,8, false⟩, [68, 18, 94, 96, 24, 10], ⟨268, true, (1941/20000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [59, 82, 4, 85, 16, 109, 23], ⟨27, true, (67217/500000)⟩⟩]
def state27 : List Endpoint := [⟨27, true, (67217/500000)⟩, ⟨268, true, (1941/20000)⟩, ⟨236, true, (4973/50000)⟩, ⟨16, true, (33309/200000)⟩, ⟨67, true, (135071/1000000)⟩, ⟨467, true, (206691/1000000)⟩, ⟨267, true, (21487/200000)⟩, ⟨579, true, (60119/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨27, true, (67217/500000)⟩, ⟨268, true, (1941/20000)⟩, ⟨236, true, (4973/50000)⟩, ⟨16, true, (33309/200000)⟩, ⟨67, true, (135071/1000000)⟩, ⟨467, true, (206691/1000000)⟩, ⟨267, true, (21487/200000)⟩, ⟨579, true, (60119/500000)⟩, ⟨156, true, (363471/1000000)⟩, ⟨568, true, (117243/500000)⟩, ⟨368, true, (25949/200000)⟩, ⟨457, true, (164663/1000000)⟩, ⟨245, true, (27737/62500)⟩, ⟨24, true, (340397/1000000)⟩, ⟨157, true, (46641/500000)⟩, ⟨46, true, (4821/31250)⟩, ⟨248, true, (83923/500000)⟩, ⟨146, false, (138891/250000)⟩, ⟨356, false, (446989/1000000)⟩, ⟨148, true, (49641/250000)⟩, ⟨56, true, (227903/1000000)⟩, ⟨456, false, (381653/1000000)⟩, ⟨138, false, (59393680647/100000000000)⟩, ⟨135, false, (208303/250000)⟩, ⟨345, false, (22645922537/62500000000)⟩, ⟨249, false, (872261/1000000)⟩, ⟨124, false, (431859228107/500000000000)⟩, ⟨245, false, (283826421109/500000000000)⟩, ⟨123, false, (306240890989/500000000000)⟩, ⟨235, false, (705473/1000000)⟩, ⟨15, false, (151654374241/250000000000)⟩, ⟨45, false, (281467110309/500000000000)⟩, ⟨13, false, (151654374241/250000000000)⟩, ⟨34, false, (19016522197/25000000000)⟩, ⟨24, false, (28378745837/50000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (88943497831/250000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (79231127053/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (77517936607/125000000000)⟩, ⟨345, true, (41697/250000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (54293069107/125000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (5869595277/62500000000)⟩, ⟨234, true, (13134847331/62500000000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (48175613463/100000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (85641201031/125000000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 17, 18, 23, 26, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 33, [12, 34], ⟨45, true, (275389/1000000)⟩⟩, ⟨.polynomial 23, [7, 39], ⟨124, true, (141457/200000)⟩⟩, ⟨.polynomial 34, [65, 5, 48], ⟨13, true, (70509/200000)⟩⟩, ⟨.polynomial 24, [66, 7, 47], ⟨37, true, (321071/1000000)⟩⟩, ⟨.polynomial 25, [67, 61, 14], ⟨38, true, (63149/200000)⟩⟩, ⟨.polynomial 26, [66, 61, 12], ⟨59, true, (153119/500000)⟩⟩, ⟨.polynomial 28, [57, 7, 15], ⟨258, true, (53067/125000)⟩⟩, ⟨.polynomial 29, [48, 12, 45], ⟨146, true, (392691/1000000)⟩⟩]
def state28 : List Endpoint := [⟨146, true, (392691/1000000)⟩, ⟨258, true, (53067/125000)⟩, ⟨59, true, (153119/500000)⟩, ⟨38, true, (63149/200000)⟩, ⟨37, true, (321071/1000000)⟩, ⟨13, true, (70509/200000)⟩, ⟨124, true, (141457/200000)⟩, ⟨45, true, (275389/1000000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 38, [21, 60, 73, 20, 34], ⟨25, true, (109481/500000)⟩⟩, ⟨.polynomial 3, [7, 60, 62, 61, 36], ⟨126, true, (46759/250000)⟩⟩, ⟨.polynomial 35, [63, 3, 26, 61, 37], ⟨268, true, (97051/1000000)⟩⟩, ⟨.polynomial 6, [66, 54, 23, 59, 35], ⟨248, true, (20981/125000)⟩⟩, ⟨.polynomial 39, [3, 54, 6, 24, 43], ⟨259, true, (138799/500000)⟩⟩, ⟨.polynomial 40, [28, 64, 33, 66, 34], ⟨26, true, (93127/1000000)⟩⟩, ⟨.polynomial 10, [63, 71, 33, 77, 62, 17, 36], ⟨46, true, (154273/1000000)⟩⟩, ⟨.polynomial 31, [62, 68, 23, 70, 61, 27, 41], ⟨356, true, (25559/125000)⟩⟩]
def state29 : List Endpoint := [⟨356, true, (25559/125000)⟩, ⟨46, true, (154273/1000000)⟩, ⟨26, true, (93127/1000000)⟩, ⟨259, true, (138799/500000)⟩, ⟨248, true, (20981/125000)⟩, ⟨268, true, (97051/1000000)⟩, ⟨126, true, (46759/250000)⟩, ⟨25, true, (109481/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 36, [15, 61, 27, 13, 77, 65, 39], ⟨47, true, (169627/1000000)⟩⟩, ⟨.polynomial 14, [29, 63, 68, 66, 70, 64, 45], ⟨456, true, (257793/1000000)⟩⟩, ⟨.polynomial 41, [30, 56, 69, 59, 71, 32, 39], ⟨127, true, (76767/500000)⟩⟩, ⟨.polynomial 42, [31, 55, 61, 0, 6, 60, 44], ⟨157, true, (93283/1000000)⟩⟩, ⟨.polynomial 16, [6, 5, 73], ⟨24, true, (851/2500)⟩⟩, ⟨.polynomial 19, [4, 80, 62], ⟨14, true, (355627/1000000)⟩⟩, ⟨.polynomial 43, [83, 81, 2], ⟨15, true, (279283/1000000)⟩⟩, ⟨.polynomial 20, [25, 74, 7], ⟨235, true, (99233/250000)⟩⟩]
def state30 : List Endpoint := [⟨235, true, (99233/250000)⟩, ⟨15, true, (279283/1000000)⟩, ⟨14, true, (355627/1000000)⟩, ⟨24, true, (851/2500)⟩, ⟨157, true, (93283/1000000)⟩, ⟨127, true, (76767/500000)⟩, ⟨456, true, (257793/1000000)⟩, ⟨47, true, (169627/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨235, true, (99233/250000)⟩, ⟨15, true, (279283/1000000)⟩, ⟨14, true, (355627/1000000)⟩, ⟨24, true, (851/2500)⟩, ⟨157, true, (93283/1000000)⟩, ⟨127, true, (76767/500000)⟩, ⟨456, true, (257793/1000000)⟩, ⟨356, true, (25559/125000)⟩, ⟨46, true, (154273/1000000)⟩, ⟨26, true, (93127/1000000)⟩, ⟨259, true, (138799/500000)⟩, ⟨248, true, (20981/125000)⟩, ⟨268, true, (97051/1000000)⟩, ⟨126, true, (46759/250000)⟩, ⟨146, true, (392691/1000000)⟩, ⟨59, true, (153119/500000)⟩, ⟨38, true, (63149/200000)⟩, ⟨37, true, (321071/1000000)⟩, ⟨27, true, (67217/500000)⟩, ⟨236, true, (4973/50000)⟩, ⟨146, false, (138891/250000)⟩, ⟨356, false, (446989/1000000)⟩, ⟨456, false, (381653/1000000)⟩, ⟨249, false, (872261/1000000)⟩, ⟨245, false, (283826421109/500000000000)⟩, ⟨235, false, (705473/1000000)⟩, ⟨15, false, (151654374241/250000000000)⟩, ⟨13, false, (151654374241/250000000000)⟩, ⟨34, false, (19016522197/25000000000)⟩, ⟨24, false, (28378745837/50000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (88943497831/250000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (79231127053/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (77517936607/125000000000)⟩, ⟨345, true, (41697/250000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (5869595277/62500000000)⟩, ⟨234, true, (13134847331/62500000000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (48175613463/100000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (85641201031/125000000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 16, 18, 19, 20, 24, 26, 41, 42, 45, 49, 51, 53, 54, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 68, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 21, [45, 44, 6], ⟨245, true, (443793/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [30, 46, 9, 10, 17, 47, 42], ⟨368, true, (64873/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [28, 6, 53, 55, 11, 46, 15], ⟨267, true, (26859/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [29, 7, 54, 56, 11, 9, 17], ⟨467, true, (41339/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [29, 11, 48, 23, 22, 21, 57], ⟨67, true, (67537/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [29, 11, 49, 50, 62, 7, 6], ⟨16, true, (83273/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,3, false⟩, [30, 12, 50, 51, 53, 6], ⟨236, true, (99461/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [27, 40, 3, 43, 10, 64, 16], ⟨27, true, (26887/200000)⟩⟩]
def state31 : List Endpoint := [⟨27, true, (26887/200000)⟩, ⟨236, true, (99461/1000000)⟩, ⟨16, true, (83273/500000)⟩, ⟨67, true, (67537/500000)⟩, ⟨467, true, (41339/200000)⟩, ⟨267, true, (26859/250000)⟩, ⟨368, true, (64873/500000)⟩, ⟨245, true, (443793/1000000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 23, [5, 41], ⟨124, true, (353643/500000)⟩⟩, ⟨.polynomial 24, [64, 4, 47], ⟨37, true, (160537/500000)⟩⟩, ⟨.polynomial 25, [65, 59, 8], ⟨38, true, (157873/500000)⟩⟩, ⟨.polynomial 4, [67, 52, 0, 54, 39], ⟨358, true, (76499/500000)⟩⟩, ⟨.polynomial 14, [11, 51, 56, 54, 57, 52, 34], ⟨123, true, (413711/1000000)⟩⟩, ⟨.polynomial 42, [12, 44, 50, 18, 23, 49, 36], ⟨157, true, (23321/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [41, 53, 8, 69, 66, 2, 49], ⟨568, true, (234487/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [40, 22, 59, 8, 7, 5, 68], ⟨67, true, (5403/40000)⟩⟩]
def state32 : List Endpoint := [⟨67, true, (5403/40000)⟩, ⟨568, true, (234487/1000000)⟩, ⟨157, true, (23321/250000)⟩, ⟨123, true, (413711/1000000)⟩, ⟨358, true, (76499/500000)⟩, ⟨38, true, (157873/500000)⟩, ⟨37, true, (160537/500000)⟩, ⟨124, true, (353643/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨67, true, (5403/40000)⟩, ⟨568, true, (234487/1000000)⟩, ⟨157, true, (23321/250000)⟩, ⟨123, true, (413711/1000000)⟩, ⟨38, true, (157873/500000)⟩, ⟨124, true, (353643/500000)⟩, ⟨245, true, (443793/1000000)⟩, ⟨26, true, (93127/1000000)⟩, ⟨248, true, (20981/125000)⟩, ⟨268, true, (97051/1000000)⟩, ⟨59, true, (153119/500000)⟩, ⟨356, false, (446989/1000000)⟩, ⟨456, false, (381653/1000000)⟩, ⟨245, false, (283826421109/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 5, 7, 15, 25, 27, 28, 31, 37, 38, 40, 46, 48, 49, 50, 52, 54, 55, 57, 60, 61, 64, 65, 66, 69, 70, 71, 73] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 24, [29, 0, 19], ⟨37, true, (12843/40000)⟩⟩, ⟨.polynomial 44, [1, 25, 15], ⟨69, true, (12843/40000)⟩⟩, ⟨.polynomial 28, [24, 11, 3], ⟨258, true, (212269/500000)⟩⟩, ⟨.polynomial 35, [26, 0, 11, 25, 16], ⟨268, true, (24263/250000)⟩⟩, ⟨.polynomial 41, [10, 20, 26, 22, 27, 6, 16], ⟨127, true, (30707/200000)⟩⟩, ⟨.polynomial 45, [12, 30, 1], ⟨28, true, (283179/1000000)⟩⟩]
def state33 : List Endpoint := [⟨28, true, (283179/1000000)⟩, ⟨127, true, (30707/200000)⟩, ⟨268, true, (24263/250000)⟩, ⟨258, true, (212269/500000)⟩, ⟨69, true, (12843/40000)⟩, ⟨37, true, (12843/40000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10]), ((-283179/1000000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-157873/500000),[])]
def factor3 : Polynomial := [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12]), ((-347/500),[])]
def factor4 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-153119/500000),[])]
def factor5 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-413711/1000000),[])]
def factor7 : Polynomial := [((556207/1000000),[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])]
def factor8 : Polynomial := [(1,[5]), (-1,[1, 5]), (1,[1, 3]), ((-353643/500000),[])]
def factor9 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[6, 13]), (-1,[5, 6]), (-1,[7, 12]), (1,[5, 12]), ((-279/1000),[])]
def factor12 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5]), ((-30707/200000),[])]
def factor14 : Polynomial := [(-1,[8, 13]), (1,[7, 8]), (1,[6, 13]), (1,[9, 12]), (-1,[6, 9]), (-1,[7, 12]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[7]), (-1,[1, 7]), (-1,[3, 6]), (1,[1, 3]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8]), ((-12843/40000),[])]
def factor20 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation23
def rel : Relation := Relation.quad (0,2,6,9) [7] false
end CoordinateRelation23
def factor23 : Polynomial := [(1,[1, 7]), (-1,[0, 1]), (1,[6, 13]), (-1,[7, 12]), (1,[0, 12]), ((-449/1000),[])]
namespace CoordinateRelation24
def terms : SignedPoly := earSupportTerms (5,9,1,6,3) true (323761/250000)
end CoordinateRelation24
def factor24 : Polynomial := [((446989/1000000),[4, 13]), ((169611/200000),[2, 13]), ((-446989/1000000),[12]), ((-169611/200000),[2]), ((-323761/250000),[6, 13]), ((323761/250000),[6]), ((323761/250000),[7, 12]), ((-323761/250000),[4, 7])]
def factor25 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[8, 13]), (-1,[0, 8]), (-1,[9, 12]), (1,[0, 12]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12]), ((-12843/40000),[])]
def factor28 : Polynomial := [(1,[5]),(-1,[3])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state33, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨28, true, (283179/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)
    change (((283179/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,8)) at he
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
  · have he := hb (⟨38, true, (157873/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((157873/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨39, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (153119/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((153119/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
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
  · have he := hb (⟨123, true, (413711/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((413711/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨245, true, (443793/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)
    change (((443793/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,5)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨124, true, (353643/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,1) true hs (by decide) (by decide +kernel)
    change (((353643/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,1)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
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
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨127, true, (30707/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,7) false hs (by decide) (by decide +kernel)
    change (((30707/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨679, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨36, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨37, true, (12843/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,7) true hs (by decide) (by decide +kernel)
    change (((12843/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,7)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,6,9) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation23.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation23.rel.index facts true).getD [] = (CoordinateRelation23.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation23.rel.terms) hs (by decide +kernel) hr
    unfold factor23
    norm_num [CoordinateRelation23.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := ear_support_clause hs 5 9 1 6 3 true (3049/10000) (2641/5000) (3049/10000) (323761/250000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (5,9,1) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨159, true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (9,1,6) true (2641/5000) (279/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨169, true, (279/1000)⟩) (by decide +kernel)))
      (square_floor hs (1,6,3) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨136, true, (93/1000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation24.terms) hs (by decide +kernel) hr
    have hU := hb (⟨356, false, (446989/1000000)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,6)) ≤ (((446989/1000000):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds true (Bracket.eval W (3,5,9)) :=
      Bracket.read_sound (b := (3,5,9)) (sg := true) hs (by decide +kernel)
    have hy : 0 ≤ sgArea true (Bracket.eval W (3,5,9)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor24
    norm_num [CoordinateRelation24.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨79, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,9)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨69, true, (12843/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,9) true hs (by decide) (by decide +kernel)
    change (((12843/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,9)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]

def terminalBox : Box := [((186991/1000000),(174047/500000)), ((35393/250000),(170481/500000)), ((750333/1000000),(817323/1000000)), ((665113/1000000),(12284/15625)), ((665113/1000000),(12284/15625)), ((665113/1000000),(105487/125000)), ((200973/500000),(62187/125000)), ((91051/500000),(299091/1000000)), ((184869/1000000),(77489/200000)), ((492601/1000000),(187369/250000)), ((957461/1000000),1), ((292617/1000000),(85843/200000)), ((190423/1000000),(425039/1000000)), ((231653/250000),1)]

def box0 : Box := [((75097/500000),(39279/100000)), ((129527/1000000),(194663/500000)), ((146407/200000),(208303/250000)), ((309733/500000),(208303/250000)), ((309733/500000),(208303/250000)), ((77941/125000),(434093/500000)), ((181673/500000),(579827/1000000)), ((154233/1000000),(35507/100000)), ((153753/1000000),(434959/1000000)), ((450223/1000000),(770219/1000000)), ((930081/1000000),1), ((285021/1000000),(491771/1000000)), ((129527/1000000),(9457/20000)), ((112101/125000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(75097/500000)⟩, ⟨1,1,true,(129527/1000000)⟩, ⟨2,11,true,(285021/1000000)⟩, ⟨3,0,false,(39279/100000)⟩, ⟨3,2,true,(146407/200000)⟩, ⟨3,13,true,(112101/125000)⟩, ⟨4,12,false,(9457/20000)⟩, ⟨5,12,true,(129527/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((75097/500000),(39279/100000)), ((129527/1000000),(356689/1000000)), ((146407/200000),(51897/62500)), ((632081/1000000),(208303/250000)), ((309733/500000),(409157/500000)), ((127493/200000),(864981/1000000)), ((181673/500000),(579827/1000000)), ((154233/1000000),(35507/100000)), ((153753/1000000),(434959/1000000)), ((450223/1000000),(770219/1000000)), ((187063/200000),1), ((285021/1000000),(60769/125000)), ((129527/1000000),(9457/20000)), ((112101/125000),1)]
def cutGroup1 : List Cut := [⟨6,1,false,(356689/1000000)⟩, ⟨7,4,false,(409157/500000)⟩, ⟨8,5,true,(127493/200000)⟩, ⟨9,2,false,(51897/62500)⟩, ⟨9,3,true,(632081/1000000)⟩, ⟨9,10,true,(187063/200000)⟩, ⟨9,11,false,(60769/125000)⟩, ⟨10,5,false,(864981/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((75097/500000),(39279/100000)), ((129527/1000000),(356689/1000000)), ((146407/200000),(51897/62500)), ((632081/1000000),(208303/250000)), ((309733/500000),(409157/500000)), ((127493/200000),(864981/1000000)), ((181673/500000),(569289/1000000)), ((158229/1000000),(353453/1000000)), ((16657/100000),(429147/1000000)), ((450223/1000000),(76669/100000)), ((187063/200000),1), ((285021/1000000),(60769/125000)), ((71179/500000),(9457/20000)), ((112101/125000),1)]
def cutGroup2 : List Cut := [⟨11,12,true,(71179/500000)⟩, ⟨12,6,false,(574777/1000000)⟩, ⟨13,8,true,(16657/100000)⟩, ⟨14,8,false,(429147/1000000)⟩, ⟨15,9,false,(76669/100000)⟩, ⟨16,7,true,(158229/1000000)⟩, ⟨17,7,false,(353453/1000000)⟩, ⟨18,6,false,(569289/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((85319/500000),(39279/100000)), ((8161/62500),(356689/1000000)), ((146407/200000),(51897/62500)), ((632081/1000000),(409157/500000)), ((632081/1000000),(409157/500000)), ((127493/200000),(431209/500000)), ((73743/200000),(569289/1000000)), ((158229/1000000),(172577/500000)), ((16657/100000),(429147/1000000)), ((459243/1000000),(76669/100000)), ((187063/200000),1), ((285021/1000000),(60769/125000)), ((71179/500000),(9457/20000)), ((112101/125000),1)]
def cutGroup3 : List Cut := [⟨19,9,true,(459243/1000000)⟩, ⟨20,5,false,(431209/500000)⟩, ⟨21,1,true,(8161/62500)⟩, ⟨22,3,false,(409157/500000)⟩, ⟨22,4,true,(632081/1000000)⟩, ⟨23,6,true,(73743/200000)⟩, ⟨24,7,false,(172577/500000)⟩, ⟨0,0,true,(85319/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((85319/500000),(381403/1000000)), ((26887/200000),(175321/500000)), ((1479/2000),(51897/62500)), ((632081/1000000),(409157/500000)), ((632081/1000000),(801711/1000000)), ((127493/200000),(431209/500000)), ((73743/200000),(569289/1000000)), ((158229/1000000),(172577/500000)), ((16657/100000),(429147/1000000)), ((459243/1000000),(76669/100000)), ((187063/200000),1), ((287543/1000000),(60769/125000)), ((71179/500000),(449069/1000000)), ((909257/1000000),1)]
def cutGroup4 : List Cut := [⟨1,1,true,(26887/200000)⟩, ⟨2,11,true,(287543/1000000)⟩, ⟨3,0,false,(381403/1000000)⟩, ⟨3,2,true,(1479/2000)⟩, ⟨3,13,true,(909257/1000000)⟩, ⟨4,12,false,(449069/1000000)⟩, ⟨6,1,false,(175321/500000)⟩, ⟨7,4,false,(801711/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((85319/500000),(381403/1000000)), ((26887/200000),(175321/500000)), ((1479/2000),(51549/62500)), ((161137/250000),(409157/500000)), ((632081/1000000),(801711/1000000)), ((161833/250000),(858953/1000000)), ((73743/200000),(282289/500000)), ((158229/1000000),(172577/500000)), ((16657/100000),(429147/1000000)), ((459243/1000000),(76669/100000)), ((236171/250000),1), ((287543/1000000),(461309/1000000)), ((31989/200000),(449069/1000000)), ((909257/1000000),1)]
def cutGroup5 : List Cut := [⟨8,5,true,(161833/250000)⟩, ⟨9,2,false,(51549/62500)⟩, ⟨9,3,true,(161137/250000)⟩, ⟨9,10,true,(236171/250000)⟩, ⟨9,11,false,(461309/1000000)⟩, ⟨10,5,false,(858953/1000000)⟩, ⟨11,12,true,(31989/200000)⟩, ⟨12,6,false,(282289/500000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((85319/500000),(381403/1000000)), ((26887/200000),(175321/500000)), ((1479/2000),(51549/62500)), ((161137/250000),(409157/500000)), ((632081/1000000),(801711/1000000)), ((161833/250000),(858953/1000000)), ((73743/200000),(542361/1000000)), ((166123/1000000),(333517/1000000)), ((10783/62500),(51599/125000)), ((474519/1000000),(379471/500000)), ((236171/250000),1), ((287543/1000000),(461309/1000000)), ((31989/200000),(449069/1000000)), ((909257/1000000),1)]
def cutGroup6 : List Cut := [⟨13,8,true,(10783/62500)⟩, ⟨14,8,false,(51599/125000)⟩, ⟨15,9,false,(379471/500000)⟩, ⟨25,9,true,(232559/500000)⟩, ⟨16,7,true,(166123/1000000)⟩, ⟨17,7,false,(333517/1000000)⟩, ⟨18,6,false,(542361/1000000)⟩, ⟨19,9,true,(474519/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((186991/1000000),(381403/1000000)), ((139201/1000000),(175321/500000)), ((1479/2000),(51549/62500)), ((161137/250000),(801711/1000000)), ((161137/250000),(801711/1000000)), ((161833/250000),(53443/62500)), ((15263/40000),(542361/1000000)), ((166123/1000000),(333517/1000000)), ((10783/62500),(51599/125000)), ((474519/1000000),(379471/500000)), ((236171/250000),1), ((292617/1000000),(461309/1000000)), ((31989/200000),(449069/1000000)), ((909257/1000000),1)]
def cutGroup7 : List Cut := [⟨20,5,false,(53443/62500)⟩, ⟨21,1,true,(1087/8000)⟩, ⟨22,3,false,(801711/1000000)⟩, ⟨22,4,true,(161137/250000)⟩, ⟨23,6,true,(15263/40000)⟩, ⟨0,0,true,(186991/1000000)⟩, ⟨1,1,true,(139201/1000000)⟩, ⟨2,11,true,(292617/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((186991/1000000),(174047/500000)), ((139201/1000000),(170481/500000)), ((750333/1000000),(817323/1000000)), ((161137/250000),(801711/1000000)), ((161137/250000),(12284/15625)), ((658433/1000000),(53443/62500)), ((15263/40000),(542361/1000000)), ((166123/1000000),(333517/1000000)), ((10783/62500),(51599/125000)), ((474519/1000000),(379471/500000)), ((236171/250000),1), ((292617/1000000),(461309/1000000)), ((31989/200000),(425039/1000000)), ((231653/250000),1)]
def cutGroup8 : List Cut := [⟨3,0,false,(174047/500000)⟩, ⟨3,2,true,(750333/1000000)⟩, ⟨3,13,true,(231653/250000)⟩, ⟨4,12,false,(425039/1000000)⟩, ⟨6,1,false,(170481/500000)⟩, ⟨7,4,false,(12284/15625)⟩, ⟨8,5,true,(658433/1000000)⟩, ⟨9,2,false,(817323/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((186991/1000000),(174047/500000)), ((139201/1000000),(170481/500000)), ((750333/1000000),(817323/1000000)), ((665113/1000000),(801711/1000000)), ((161137/250000),(12284/15625)), ((658433/1000000),(851493/1000000)), ((15263/40000),(542361/1000000)), ((166123/1000000),(333517/1000000)), ((90567/500000),(77489/200000)), ((474519/1000000),(187369/250000)), ((957461/1000000),1), ((292617/1000000),(85843/200000)), ((190423/1000000),(425039/1000000)), ((231653/250000),1)]
def cutGroup9 : List Cut := [⟨9,3,true,(665113/1000000)⟩, ⟨9,10,true,(957461/1000000)⟩, ⟨9,11,false,(85843/200000)⟩, ⟨10,5,false,(851493/1000000)⟩, ⟨11,12,true,(190423/1000000)⟩, ⟨13,8,true,(90567/500000)⟩, ⟨14,8,false,(77489/200000)⟩, ⟨15,9,false,(187369/250000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((186991/1000000),(174047/500000)), ((139201/1000000),(170481/500000)), ((750333/1000000),(817323/1000000)), ((665113/1000000),(801711/1000000)), ((161137/250000),(12284/15625)), ((665113/1000000),(851493/1000000)), ((384291/1000000),(62187/125000)), ((91051/500000),(299091/1000000)), ((184869/1000000),(77489/200000)), ((492601/1000000),(187369/250000)), ((957461/1000000),1), ((292617/1000000),(85843/200000)), ((190423/1000000),(425039/1000000)), ((231653/250000),1)]
def cutGroup10 : List Cut := [⟨25,9,true,(492601/1000000)⟩, ⟨16,7,true,(175773/1000000)⟩, ⟨17,7,false,(299091/1000000)⟩, ⟨26,8,true,(184869/1000000)⟩, ⟨18,6,false,(62187/125000)⟩, ⟨18,7,true,(91051/500000)⟩, ⟨27,6,true,(384291/1000000)⟩, ⟨28,5,true,(665113/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def cutGroup11 : List Cut := [⟨20,5,false,(105487/125000)⟩, ⟨21,1,true,(35393/250000)⟩, ⟨22,3,false,(12284/15625)⟩, ⟨22,4,true,(665113/1000000)⟩, ⟨23,6,true,(200973/500000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state33, e.Holds (areaVars W)) :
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

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hAQS hBEP hBFP
  have hx := p.domain.area_vars
  have hr := clauses_hold p hbox hs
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
  have hkept31 := retain_endpoints hstate30 retainChecked31
  have hstate31 := replayWithCorners_sound hs hx hr hkept31 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hkept33 := retain_endpoints hstate32 retainChecked33
  have hstate33 := replayWithCorners_sound hs hx hr hkept33 checked33
  exact coordinate_bounds p hbox hs hstate33


end Stage1

namespace Stage2

def facts : List SFact := [Bracket.fact (9,2,7) false, Bracket.fact (7,8,9) true, Bracket.fact (6,8,9) true, Bracket.fact (1,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,5,7) true, Bracket.fact (3,5,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,5,7) true, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) true, Bracket.fact (0,7,9) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) true :: Bracket.fact (0,7,9) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-172780160517/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 7 false
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((2522568049/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,4,7) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-241864294297/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-53464945441/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-11478151979/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,4,7) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,5,7) true) := by
    apply Bracket.fact_intro (2,5,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 5 7 false
            [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1])] ((-12023820141/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,5,7) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((2096450491/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,6,8) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,6,9) true) := by
    apply Bracket.fact_intro (2,6,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((-31361832201/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-141868411527/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,7,8) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-11367423249/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (3,5,6) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-3737720691/12500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (3,5,7) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-183011/500000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-170926334319/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-45942087747/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-56965882373/200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-57932229933/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((-82568260063/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-286649706163/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb18 := (Bracket.fact (6,8,9) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (7,8,9) true) := by
    apply Bracket.fact_intro (7,8,9) true
    have hl := p.domain.abs_clearance (a := 7) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 7 8 9 false
            [(-1,[10, 13]), (1,[9, 10]), (1,[8, 13]), (1,[11, 12]), (-1,[8, 11]), (-1,[9, 12])] ((-5479540139/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb19 := (Bracket.fact (7,8,9) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (9,2,7) false) := by
    apply Bracket.fact_intro (9,2,7) false
    change sarea (W 9) (W 2) (W 7) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 9 2 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (9,2,7)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (9,2,7) true) :: tb19
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (9,2,7) true hp,ht19⟩
    have hl := p.domain.triangle_checked (t := (2,3,9)) (sg := true) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 9 true
          [(1,[2, 13]), (-1,[1, 13])] ((675751/1000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb20 := (Bracket.fact (9,2,7) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  exact ht20

def seeds : List Endpoint := [⟨139, false, (139102452977/250000000000)⟩, ⟨356, false, (204852534503/500000000000)⟩, ⟨245, false, (510214074867/1000000000000)⟩, ⟨45, false, (247501921107/500000000000)⟩, ⟨39, false, (185992355639/250000000000)⟩, ⟨38, false, (414396059083/1000000000000)⟩, ⟨35, false, (811498791323/1000000000000)⟩, ⟨29, false, (185114349619/500000000000)⟩, ⟨469, true, (170926334319/500000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (3306216849/15625000000)⟩, ⟨368, true, (22340565497/200000000000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (4240101143/6250000000)⟩, ⟨134, true, (665113/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (68071649963/125000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨58, true, (56039918737/100000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (2402315981/7812500000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (18016710733/25000000000)⟩, ⟨34, true, (272870857313/500000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,1,9) false (139102452977/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((139102452977/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,6) true (204852534503/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 6 true
              [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2])] ((204852534503/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (510214074867/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((510214074867/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (247501921107/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((247501921107/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (185992355639/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((185992355639/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (414396059083/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((414396059083/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (811498791323/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((811498791323/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (185114349619/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((185114349619/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    floor_seed hs (4,6,9) false (170926334319/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 6 9 true
              [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-170926334319/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (3306216849/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-3306216849/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,6,8) false (22340565497/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 6 8 true
              [(1,[6, 11]), (-1,[2, 11]), (-1,[7, 10]), (1,[2, 7])] ((-22340565497/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (4240101143/6250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-4240101143/6250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (665113/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-665113/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,9) true (68071649963/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-68071649963/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (56039918737/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-56039918737/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (2402315981/7812500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-2402315981/7812500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (18016710733/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-18016710733/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (272870857313/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-272870857313/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,3,9)]), (1,[(3,6,7)]), (1,[(9,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C0

namespace C1
def rel : Relation := Relation.fan (0,2,9) 7
def clause : Clause := [[(1,[29]), (-1,[27]), (-1,[279]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,2,3,5,9⟩
def clause : Clause := [[(-1,[23, 59]), (1,[25, 39]), (-1,[29, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,2,5,7,9⟩
def clause : Clause := [[(-1,[25, 79]), (1,[27, 59]), (-1,[29, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨0,3,4,5,9⟩
def clause : Clause := [[(-1,[34, 59]), (1,[35, 49]), (-1,[39, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (-1,[36, 58]), (1,[38, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨0,3,5,8,9⟩
def clause : Clause := [[(1,[35, 89]), (-1,[38, 59]), (-1,[39, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨0,3,6,8,9⟩
def clause : Clause := [[(-1,[36, 89]), (1,[38, 69]), (-1,[39, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,0,2,4,9⟩
def clause : Clause := [[(-1,[25, 459]), (1,[45, 259]), (-1,[59, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,0,4,6,9⟩
def clause : Clause := [[(1,[45, 569]), (-1,[56, 459]), (-1,[59, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨6,2,4,5,9⟩
def clause : Clause := [[(-1,[246, 569]), (-1,[256, 469]), (1,[269, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨9,0,2,4,7⟩
def clause : Clause := [[(1,[29, 479]), (-1,[49, 279]), (-1,[79, 249])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨9,0,2,5,7⟩
def clause : Clause := [[(1,[29, 579]), (-1,[59, 279]), (-1,[79, 259])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨9,0,2,6,7⟩
def clause : Clause := [[(1,[29, 679]), (-1,[69, 279]), (-1,[79, 269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 3 1 0 2 7 9
def clause : Clause := [[(1,[27, 139]), (-1,[279, 13]), (-1,[79, 123]), (-1,[29, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (1,[456, 123]), (-1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 7 9 2 4 5 6
def clause : Clause := [[(1,[245, 679]), (-1,[456, 279]), (-1,[256, 479]), (-1,[246, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨signed_clause hs C0.terms (by
      have hS := p.triangle_spread (i := 0) (j := 2) (k := 6) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 3) (c := 9) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 9) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 3)|+|sarea (W 6) (W 7) (W 9)| ≤ sarea (W 0) (W 3) (W 9) at hS
      have hb : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 9) < 0 := Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C0.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 3) (W 6) (W 7),sarea_cycle (W 9) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [4, 12], ⟨679, false, (3603/25000)⟩⟩, ⟨.polynomial 1, [8, 22, 18], ⟨27, false, (184229/1000000)⟩⟩, ⟨.polynomial 2, [30, 24, 13], ⟨38, true, (148851/500000)⟩⟩, ⟨.polynomial 3, [23, 21, 13], ⟨245, true, (397597/1000000)⟩⟩, ⟨.polynomial 3, [6, 24, 22], ⟨456, false, (64843/200000)⟩⟩, ⟨.polynomial 4, [37, 28, 36, 34, 9], ⟨25, true, (152569/500000)⟩⟩, ⟨.polynomial 5, [0, 27, 37, 31, 4], ⟨59, true, (73719/250000)⟩⟩, ⟨.polynomial 6, [37, 0, 34, 33, 13], ⟨49, true, (2883/6250)⟩⟩]
def state0 : List Endpoint := [⟨49, true, (2883/6250)⟩, ⟨59, true, (73719/250000)⟩, ⟨25, true, (152569/500000)⟩, ⟨456, false, (64843/200000)⟩, ⟨245, true, (397597/1000000)⟩, ⟨38, true, (148851/500000)⟩, ⟨27, false, (184229/1000000)⟩, ⟨679, false, (3603/25000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [37, 30, 36, 32, 13], ⟨56, true, (287501/1000000)⟩⟩, ⟨.polynomial 8, [6, 2, 36, 33, 15], ⟨89, true, (293717/500000)⟩⟩, ⟨.polynomial 9, [38, 0, 37, 32, 15], ⟨69, true, (287583/1000000)⟩⟩, ⟨.polynomial 10, [40, 25, 39, 26, 12], ⟨13, true, (317581/1000000)⟩⟩, ⟨.polynomial 11, [6, 21, 5, 8, 15], ⟨259, true, (147089/500000)⟩⟩, ⟨.polynomial 12, [4, 22, 6, 23, 16], ⟨569, true, (5627/31250)⟩⟩, ⟨.polynomial 13, [34, 0, 32, 22, 9], ⟨269, true, (14971/100000)⟩⟩, ⟨.polynomial 14, [7, 32, 36, 34, 22], ⟨479, true, (126333/500000)⟩⟩]
def state1 : List Endpoint := [⟨479, true, (126333/500000)⟩, ⟨269, true, (14971/100000)⟩, ⟨569, true, (5627/31250)⟩, ⟨259, true, (147089/500000)⟩, ⟨13, true, (317581/1000000)⟩, ⟨69, true, (287583/1000000)⟩, ⟨89, true, (293717/500000)⟩, ⟨56, true, (287501/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [9, 33, 37, 3, 23], ⟨579, true, (2312/15625)⟩⟩, ⟨.polynomial 16, [6, 34, 38, 2, 16], ⟨29, true, (282183/1000000)⟩⟩, ⟨.polynomial 17, [16, 18, 35, 6, 0, 31, 39], ⟨123, false, (25123/50000)⟩⟩, ⟨.polynomial 18, [14, 0, 37, 35, 39, 34, 33], ⟨245, false, (408139/1000000)⟩⟩, ⟨.polynomial 18, [16, 34, 38, 36, 40, 35, 1], ⟨456, true, (322263/1000000)⟩⟩, ⟨.polynomial 19, [0, 38, 39, 5, 41, 4, 20], ⟨245, true, (233241/500000)⟩⟩]
def state2 : List Endpoint := [⟨245, true, (233241/500000)⟩, ⟨456, true, (322263/1000000)⟩, ⟨245, false, (408139/1000000)⟩, ⟨123, false, (25123/50000)⟩, ⟨29, true, (282183/1000000)⟩, ⟨579, true, (2312/15625)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6))) : False := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hAQS hBEP hBFP
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
  have hb := seeds_hold p hbox hs
  have hstate0 := replayWithCorners_sound hs hx hr hb checked0
  have hstate1 := replayWithCorners_sound hs hx hr hstate0 checked1
  have hstate2 := replayWithCorners_sound hs hx hr hstate1 checked2
  exact false_of_endpoints (index := areaIndex (2,4,5))
    (l := 0) (u := 2) (low := (233241/500000)) (high := (408139/1000000))
    hstate2 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage2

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
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6))) : False := by
  have hbox := BoundsRpmppmppp.bounds_hold p hc  hEHQ hAFP hAFQ hACP hAEP hAPR hAQS hBEP
  have hbox := Stage0.phaseOne_box p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hAQS hBEP hBFP
  have hbox := Stage1.phaseOne_box p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hAQS hBEP hBFP
  exact Stage2.excluded p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hAQS hBEP hBFP

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_SH.Rpmppmpppm
