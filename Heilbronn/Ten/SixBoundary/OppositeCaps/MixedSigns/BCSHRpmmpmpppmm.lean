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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCSHBoundsRpmmpmpppm

/-! The scalar contradiction of the BC/SH route Rpmmpmpppmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_SH.Rpmmpmpppmm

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

def facts : List SFact := [Bracket.fact (5,7,2) true, Bracket.fact (7,9,0) true, Bracket.fact (6,9,2) true, Bracket.fact (7,8,0) false, Bracket.fact (6,8,2) false, Bracket.fact (7,8,9) true, Bracket.fact (6,8,9) true, Bracket.fact (1,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,5,7) true, Bracket.fact (3,5,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,4,7) true, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (2,7,9) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hbox : BoundsRpmmpmpppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (2,7,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) false hBQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((4213675431/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppm.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-306203956301/5500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,6,9) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppm.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-4587570449/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (2,4,7) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppm.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-30455531013/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,7,8) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppm.Stage1.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-27726162463/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (3,5,6) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppm.Stage1.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-11910588171/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (3,5,7) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppm.Stage1.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-6081562829/40000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (4,1,6) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-2026642817161/11000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (4,6,9) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppm.Stage1.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((12204898173/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (4,7,9) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppm.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-38292124289/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (5,6,8) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppm.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-60916919391/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (5,7,8) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    apply Bracket.fact_intro (1,6,8) true
    have hl := p.domain.abs_clearance (a := 1) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppm.Stage1.terminalBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((10940208887/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (1,6,8) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppm.Stage1.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-482521331/8000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (6,8,9) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  let tb19 := (Bracket.fact (5,7,2) true) :: (Bracket.fact (7,9,0) true) :: (Bracket.fact (6,9,2) true) :: (Bracket.fact (7,8,0) false) :: (Bracket.fact (6,8,2) false) :: (Bracket.fact (7,8,9) true) :: tb13
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .hull 5, .central true, .hull 3, false, true⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨0, .central true, .hull 3, .hull 4, false, false⟩, ⟨1, .hull 5, .central false, .hull 4, false, true⟩, ⟨0, .hull 6, .central true, .hull 5, false, true⟩, ⟨1, .central true, .hull 4, .hull 5, false, true⟩]) ht13 (by rfl)
  exact ht19

def seeds : List Endpoint := [⟨149, false, (86885483/200000000)⟩, ⟨145, false, (4358427117/10000000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (183073843271/500000000000)⟩, ⟨134, false, (682065539/800000000)⟩, ⟨129, false, (139777156117/250000000000)⟩, ⟨249, false, (21604586471/25000000000)⟩, ⟨124, false, (346010599/400000000)⟩, ⟨245, false, (125530983721/200000000000)⟩, ⟨239, false, (360273/500000)⟩, ⟨123, false, (156304801323/250000000000)⟩, ⟨235, false, (360273/500000)⟩, ⟨58, false, (80789944879/100000000000)⟩, ⟨14, false, (369321/500000)⟩, ⟨39, false, (111580355471/137500000000)⟩, ⟨13, false, (78153124773/125000000000)⟩, ⟨35, false, (211613/250000)⟩, ⟨34, false, (197557254467/250000000000)⟩, ⟨29, false, (255435037931/500000000000)⟩, ⟨28, false, (125028886609/250000000000)⟩, ⟨25, false, (320483564049/500000000000)⟩, ⟨24, false, (322727437747/500000000000)⟩, ⟨23, false, (173036599989/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (38292124289/250000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (2026642817161/11000000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (5835630127/62500000000)⟩, ⟨456, true, (160879917/1250000000)⟩, ⟨145, true, (23083087/160000000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (145739663261/250000000000)⟩, ⟨349, true, (783213451697/2750000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (5641572883/10000000000)⟩, ⟨345, true, (38387/250000)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (18731537621/50000000000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (29347077357/200000000000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (17293888819/40000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (87615044847/200000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmmpmpppm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,9) false (86885483/200000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppm.Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((86885483/200000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (4358427117/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppm.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((4358427117/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,8) false (183073843271/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppm.Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((183073843271/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (682065539/800000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppm.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((682065539/800000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (139777156117/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppm.Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((139777156117/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (21604586471/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppm.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((21604586471/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (346010599/400000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppm.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((346010599/400000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (125530983721/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppm.Stage1.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((125530983721/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (360273/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppm.Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((360273/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (156304801323/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppm.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((156304801323/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (360273/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppm.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((360273/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (80789944879/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppm.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((80789944879/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (369321/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppm.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((369321/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (111580355471/137500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppm.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((111580355471/137500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (78153124773/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppm.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((78153124773/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (211613/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((211613/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (197557254467/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((197557254467/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (255435037931/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppm.Stage1.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((255435037931/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (125028886609/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppm.Stage1.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((125028886609/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (320483564049/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppm.Stage1.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((320483564049/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (322727437747/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppm.Stage1.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((322727437747/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,3) true (173036599989/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppm.Stage1.terminalBox 0 2 3 true
              [(-1,[0, 1]), (1,[0, 2])] ((173036599989/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,6,8) true (38292124289/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppm.Stage1.terminalBox 5 6 8 false
              [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-38292124289/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,6,9) false (2026642817161/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppm.Stage1.terminalBox 4 6 9 true
              [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-2026642817161/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,7) true (5835630127/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppm.Stage1.terminalBox 4 5 7 false
              [(-1,[4, 9]), (1,[3, 4]), (1,[9]), (1,[8]), (-1,[]), (-1,[3, 8])] ((-5835630127/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,6) true (160879917/1250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppm.Stage1.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-160879917/1250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,1) true (23083087/160000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-23083087/160000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (145739663261/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-145739663261/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (783213451697/2750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppm.Stage1.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-783213451697/2750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (5641572883/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppm.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-5641572883/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (38387/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppm.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-38387/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (18731537621/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppm.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-18731537621/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,3,4) true (29347077357/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppm.Stage1.terminalBox 2 3 4 false
              [(-1,[2, 3]), (1,[1, 3])] ((-29347077357/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (17293888819/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppm.Stage1.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-17293888819/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (87615044847/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppm.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-87615044847/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,9) 7
def clause : Clause := [[(1,[39]), (-1,[37]), (-1,[379]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨0,3,5,7,9⟩
def clause : Clause := [[(1,[35, 79]), (-1,[37, 59]), (-1,[39, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨2,4,5,1,6⟩
def clause : Clause := [[(1,[245, 126]), (-1,[124, 256]), (-1,[246, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,0,4,1,6⟩
def clause : Clause := [[(-1,[34, 136]), (1,[13, 346]), (-1,[36, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,0,1,6,9⟩
def clause : Clause := [[(1,[13, 369]), (-1,[36, 139]), (-1,[39, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,2,4,1,9⟩
def clause : Clause := [[(-1,[245, 159]), (-1,[125, 459]), (1,[259, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,2,4,6,7⟩
def clause : Clause := [[(-1,[124, 167]), (-1,[126, 147]), (1,[127, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨7,0,2,3,9⟩
def clause : Clause := [[(1,[27, 379]), (-1,[37, 279]), (-1,[79, 237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨8,2,3,4,5⟩
def clause : Clause := [[(-1,[238, 458]), (1,[248, 358]), (-1,[258, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨9,0,3,5,1⟩
def clause : Clause := [[(-1,[39, 159]), (1,[59, 139]), (-1,[19, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 5 2 4 7 9
def clause : Clause := [[(-1,[247, 59]), (1,[479, 25]), (-1,[279, 45]), (-1,[249, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 6 3 4 5 8
def clause : Clause := [[(-1,[345, 68]), (-1,[458, 36]), (1,[358, 46]), (-1,[348, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 5 0 3 1 6
def clause : Clause := [[(-1,[13, 256]), (-1,[136, 25]), (1,[16, 235]), (-1,[36, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 6 0 3 5 9
def clause : Clause := [[(1,[35, 269]), (-1,[359, 26]), (-1,[59, 236]), (-1,[39, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 7 0 3 5 9
def clause : Clause := [[(-1,[35, 279]), (-1,[359, 27]), (-1,[59, 237]), (1,[39, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 2 9 0 4 5 7
def clause : Clause := [[(-1,[45, 279]), (1,[457, 29]), (-1,[57, 249]), (-1,[47, 259])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (1,[456, 123]), (-1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 1 2 4 6 7
def clause : Clause := [[(-1,[246, 137]), (1,[467, 123]), (-1,[267, 134]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 4 6 0 3 5 9
def clause : Clause := [[(1,[35, 469]), (-1,[359, 46]), (-1,[59, 346]), (-1,[39, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 6 7 3 5 1 9
def clause : Clause := [[(-1,[135, 679]), (-1,[159, 367]), (1,[139, 567]), (-1,[359, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,2,7,9)
def clause : Clause := [[(-1,[27]), (-1,[79]), (1,[29]), (-1,[279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,3,5)]), (1,[(3,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C44

namespace C45
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,3,9)]), (1,[(3,6,7)]), (1,[(9,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C45

namespace C46
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (0,2,9) 7
def clause : Clause := [[(1,[29]), (-1,[27]), (-1,[279]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (0,6,9) 7
def clause : Clause := [[(1,[69]), (-1,[67]), (-1,[679]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨2,0,4,5,6⟩
def clause : Clause := [[(-1,[24, 256]), (-1,[25, 246]), (1,[26, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨3,0,5,6,7⟩
def clause : Clause := [[(-1,[35, 367]), (-1,[36, 357]), (1,[37, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨3,0,6,7,9⟩
def clause : Clause := [[(-1,[36, 379]), (1,[37, 369]), (-1,[39, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨5,0,3,4,8⟩
def clause : Clause := [[(-1,[35, 458]), (-1,[45, 358]), (1,[58, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨6,0,3,1,9⟩
def clause : Clause := [[(-1,[36, 169]), (1,[16, 369]), (-1,[69, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨9,4,5,1,6⟩
def clause : Clause := [[(-1,[459, 169]), (1,[149, 569]), (-1,[469, 159])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 0 3 2 5 7 9
def clause : Clause := [[(1,[257, 39]), (-1,[579, 23]), (-1,[279, 35]), (-1,[259, 37])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.six 2 7 4 5 1 9
def clause : Clause := [[(-1,[145, 279]), (-1,[159, 247]), (1,[149, 257]), (-1,[459, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.six 3 1 0 2 7 9
def clause : Clause := [[(1,[27, 139]), (-1,[279, 13]), (-1,[79, 123]), (-1,[29, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 3 1 0 6 7 9
def clause : Clause := [[(1,[67, 139]), (-1,[679, 13]), (-1,[79, 136]), (-1,[69, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 5 7 0 3 1 9
def clause : Clause := [[(-1,[13, 579]), (-1,[139, 57]), (-1,[19, 357]), (1,[39, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 6 7 3 4 1 9
def clause : Clause := [[(-1,[134, 679]), (-1,[149, 367]), (1,[139, 467]), (-1,[349, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨4,2,5,1,9⟩
def clause : Clause := [[(-1,[245, 149]), (-1,[124, 459]), (1,[249, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨5,4,1,6,9⟩
def clause : Clause := [[(1,[145, 569]), (-1,[456, 159]), (-1,[459, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 2 9 0 3 5 7
def clause : Clause := [[(-1,[35, 279]), (1,[357, 29]), (-1,[57, 239]), (-1,[37, 259])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨7,0,2,3,5⟩
def clause : Clause := [[(1,[27, 357]), (-1,[37, 257]), (-1,[57, 237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 7 9 0 2 4 5
def clause : Clause := [[(-1,[24, 579]), (-1,[245, 79]), (-1,[45, 279]), (1,[25, 479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨5,0,4,1,9⟩
def clause : Clause := [[(-1,[45, 159]), (-1,[15, 459]), (1,[59, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨7,0,3,5,6⟩
def clause : Clause := [[(-1,[37, 567]), (-1,[57, 367]), (1,[67, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨6,0,3,5,7⟩
def clause : Clause := [[(-1,[36, 567]), (-1,[56, 367]), (1,[67, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨7,0,3,5,9⟩
def clause : Clause := [[(-1,[37, 579]), (-1,[57, 379]), (1,[79, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨9,3,4,5,1⟩
def clause : Clause := [[(-1,[349, 159]), (1,[359, 149]), (-1,[139, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 0 5 2 1 6 7
def clause : Clause := [[(-1,[126, 57]), (-1,[167, 25]), (-1,[267, 15]), (1,[127, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 3 6 0 1 7 9
def clause : Clause := [[(1,[17, 369]), (-1,[179, 36]), (-1,[79, 136]), (-1,[19, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.affine (2,1,7,9)
def clause : Clause := [[(-1,[127]), (-1,[279]), (1,[129]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C91

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    signed_clause hs C44.terms (by
      have hS := p.triangle_spread (i := 0) (j := 2) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 3)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 0) (W 3) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C44.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 3) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C45.terms (by
      have hS := p.triangle_spread (i := 0) (j := 2) (k := 6) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 3) (c := 9) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 9) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 3)|+|sarea (W 6) (W 7) (W 9)| ≤ sarea (W 0) (W 3) (W 9) at hS
      have hb : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 9) < 0 := Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C45.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 3) (W 6) (W 7),sarea_cycle (W 9) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    signed_clause hs C91.terms (by
      have h := p.upper_area.1
      norm_num [C91.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [14, 70, 58], ⟨379, false, (219747/500000)⟩⟩, ⟨.polynomial 1, [68, 66, 33], ⟨45, true, (27937/100000)⟩⟩, ⟨.polynomial 2, [54, 51, 35], ⟨245, true, (314703/1000000)⟩⟩, ⟨.polynomial 3, [10, 55, 51], ⟨146, false, (679027/1000000)⟩⟩, ⟨.polynomial 4, [56, 49, 32], ⟨249, true, (1157/3125)⟩⟩, ⟨.polynomial 5, [54, 51, 31], ⟨258, true, (10599/31250)⟩⟩, ⟨.polynomial 6, [76, 69, 74, 71, 22], ⟨79, true, (106903/1000000)⟩⟩, ⟨.polynomial 7, [60, 56, 59, 57, 15], ⟨126, true, (158339/1000000)⟩⟩]
def state0 : List Endpoint := [⟨126, true, (158339/1000000)⟩, ⟨79, true, (106903/1000000)⟩, ⟨258, true, (10599/31250)⟩, ⟨249, true, (1157/3125)⟩, ⟨146, false, (679027/1000000)⟩, ⟨245, true, (314703/1000000)⟩, ⟨45, true, (27937/100000)⟩, ⟨379, false, (219747/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [82, 46, 79, 50, 23], ⟨346, true, (74539/500000)⟩⟩, ⟨.polynomial 9, [82, 47, 80, 48, 24], ⟨356, true, (189943/1000000)⟩⟩, ⟨.polynomial 10, [81, 46, 78, 48, 25], ⟨369, true, (14473/100000)⟩⟩, ⟨.polynomial 11, [8, 38, 61, 41, 12], ⟨259, true, (147089/1000000)⟩⟩, ⟨.polynomial 12, [55, 39, 51, 42, 13], ⟨359, true, (31431/200000)⟩⟩, ⟨.polynomial 13, [85, 40, 74, 52, 15], ⟨15, true, (116177/1000000)⟩⟩, ⟨.polynomial 14, [67, 39, 6, 43, 10], ⟨127, true, (1824/15625)⟩⟩, ⟨.polynomial 15, [85, 59, 8, 70, 14], ⟨27, true, (63451/500000)⟩⟩]
def state1 : List Endpoint := [⟨27, true, (63451/500000)⟩, ⟨127, true, (1824/15625)⟩, ⟨15, true, (116177/1000000)⟩, ⟨359, true, (31431/200000)⟩, ⟨259, true, (147089/1000000)⟩, ⟨369, true, (14473/100000)⟩, ⟨356, true, (189943/1000000)⟩, ⟨346, true, (74539/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [85, 47, 80, 57, 19], ⟨48, true, (180679/1000000)⟩⟩, ⟨.polynomial 17, [71, 48, 11, 58, 20], ⟨248, true, (13721/125000)⟩⟩, ⟨.polynomial 18, [86, 45, 79, 5, 20], ⟨59, true, (717/6250)⟩⟩, ⟨.polynomial 19, [70, 0, 63, 17, 14, 84, 39], ⟨479, true, (144189/1000000)⟩⟩, ⟨.polynomial 20, [63, 79, 51, 91, 61, 86, 23], ⟨46, true, (133487/1000000)⟩⟩, ⟨.polynomial 21, [93, 70, 59, 98, 92, 71, 32], ⟨16, true, (120373/1000000)⟩⟩, ⟨.polynomial 22, [9, 97, 3, 78, 90, 71, 38], ⟨269, true, (106121/1000000)⟩⟩, ⟨.polynomial 23, [96, 67, 10, 7, 4, 78, 37], ⟨257, true, (2243/15625)⟩⟩]
def state2 : List Endpoint := [⟨257, true, (2243/15625)⟩, ⟨269, true, (106121/1000000)⟩, ⟨16, true, (120373/1000000)⟩, ⟨46, true, (133487/1000000)⟩, ⟨479, true, (144189/1000000)⟩, ⟨59, true, (717/6250)⟩, ⟨248, true, (13721/125000)⟩, ⟨48, true, (180679/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [22, 68, 89, 19, 91, 12, 42], ⟨457, true, (18129/125000)⟩⟩, ⟨.polynomial 25, [22, 63, 74, 67, 77, 64, 35], ⟨456, true, (108721/500000)⟩⟩, ⟨.polynomial 26, [78, 63, 73, 68, 77, 64, 36], ⟨467, true, (139251/1000000)⟩⟩, ⟨.polynomial 27, [14, 6, 8, 18, 95, 1, 43], ⟨469, true, (223267/1000000)⟩⟩, ⟨.polynomial 28, [67, 51, 55, 63, 15, 53, 30], ⟨567, true, (112289/1000000)⟩⟩, ⟨.polynomial 29, [104, 8, 81], ⟨24, true, (319487/1000000)⟩⟩, ⟨.polynomial 30, [14, 95, 6], ⟨25, true, (181727/500000)⟩⟩, ⟨.polynomial 31, [15, 24, 75], ⟨29, true, (65361/200000)⟩⟩]
def state3 : List Endpoint := [⟨29, true, (65361/200000)⟩, ⟨25, true, (181727/500000)⟩, ⟨24, true, (319487/1000000)⟩, ⟨567, true, (112289/1000000)⟩, ⟨469, true, (223267/1000000)⟩, ⟨467, true, (139251/1000000)⟩, ⟨456, true, (108721/500000)⟩, ⟨457, true, (18129/125000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [103, 10, 70], ⟨13, true, (306373/1000000)⟩⟩, ⟨.polynomial 33, [100, 98, 8], ⟨45, true, (41379/125000)⟩⟩, ⟨.polynomial 34, [101, 27, 14], ⟨49, true, (86023/250000)⟩⟩, ⟨.polynomial 35, [100, 95, 6], ⟨56, true, (298289/1000000)⟩⟩, ⟨.polynomial 36, [96, 29, 59], ⟨69, true, (292903/1000000)⟩⟩, ⟨.polynomial 37, [93, 86, 27], ⟨235, true, (375943/1000000)⟩⟩, ⟨.polynomial 38, [94, 30, 76], ⟨123, true, (344339/1000000)⟩⟩, ⟨.polynomial 39, [95, 16, 28], ⟨239, true, (343851/1000000)⟩⟩]
def state4 : List Endpoint := [⟨239, true, (343851/1000000)⟩, ⟨123, true, (344339/1000000)⟩, ⟨235, true, (375943/1000000)⟩, ⟨69, true, (292903/1000000)⟩, ⟨56, true, (298289/1000000)⟩, ⟨49, true, (86023/250000)⟩, ⟨45, true, (41379/125000)⟩, ⟨13, true, (306373/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [92, 89, 14], ⟨245, true, (201721/500000)⟩⟩, ⟨.polynomial 41, [93, 88, 14], ⟨247, true, (325251/1000000)⟩⟩, ⟨.polynomial 42, [94, 19, 14], ⟨249, true, (105597/250000)⟩⟩, ⟨.polynomial 43, [72, 16, 68], ⟨146, true, (325251/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [65, 96, 23, 119, 113, 98, 85], ⟨368, true, (119799/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [66, 97, 24, 120, 26, 33, 75], ⟨569, true, (21463/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [66, 22, 111, 30, 29, 28, 77], ⟨478, true, (115069/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [66, 93, 106, 122, 114, 5, 0], ⟨467, true, (35073/250000)⟩⟩]
def state5 : List Endpoint := [⟨467, true, (35073/250000)⟩, ⟨478, true, (115069/1000000)⟩, ⟨569, true, (21463/200000)⟩, ⟨368, true, (119799/1000000)⟩, ⟨146, true, (325251/1000000)⟩, ⟨249, true, (105597/250000)⟩, ⟨247, true, (325251/1000000)⟩, ⟨245, true, (201721/500000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨467, true, (35073/250000)⟩, ⟨569, true, (21463/200000)⟩, ⟨368, true, (119799/1000000)⟩, ⟨146, true, (325251/1000000)⟩, ⟨249, true, (105597/250000)⟩, ⟨245, true, (201721/500000)⟩, ⟨239, true, (343851/1000000)⟩, ⟨123, true, (344339/1000000)⟩, ⟨235, true, (375943/1000000)⟩, ⟨69, true, (292903/1000000)⟩, ⟨56, true, (298289/1000000)⟩, ⟨49, true, (86023/250000)⟩, ⟨45, true, (41379/125000)⟩, ⟨13, true, (306373/1000000)⟩, ⟨29, true, (65361/200000)⟩, ⟨25, true, (181727/500000)⟩, ⟨24, true, (319487/1000000)⟩, ⟨456, true, (108721/500000)⟩, ⟨257, true, (2243/15625)⟩, ⟨46, true, (133487/1000000)⟩, ⟨59, true, (717/6250)⟩, ⟨27, true, (63451/500000)⟩, ⟨127, true, (1824/15625)⟩, ⟨15, true, (116177/1000000)⟩, ⟨359, true, (31431/200000)⟩, ⟨356, true, (189943/1000000)⟩, ⟨126, true, (158339/1000000)⟩, ⟨79, true, (106903/1000000)⟩, ⟨149, false, (86885483/200000000)⟩, ⟨145, false, (4358427117/10000000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (183073843271/500000000000)⟩, ⟨134, false, (682065539/800000000)⟩, ⟨129, false, (139777156117/250000000000)⟩, ⟨249, false, (21604586471/25000000000)⟩, ⟨124, false, (346010599/400000000)⟩, ⟨245, false, (125530983721/200000000000)⟩, ⟨239, false, (360273/500000)⟩, ⟨123, false, (156304801323/250000000000)⟩, ⟨235, false, (360273/500000)⟩, ⟨58, false, (80789944879/100000000000)⟩, ⟨14, false, (369321/500000)⟩, ⟨39, false, (111580355471/137500000000)⟩, ⟨35, false, (211613/250000)⟩, ⟨34, false, (197557254467/250000000000)⟩, ⟨29, false, (255435037931/500000000000)⟩, ⟨25, false, (320483564049/500000000000)⟩, ⟨24, false, (322727437747/500000000000)⟩, ⟨23, false, (173036599989/500000000000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (23083087/160000000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (145739663261/250000000000)⟩, ⟨349, true, (783213451697/2750000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (5641572883/10000000000)⟩, ⟨345, true, (38387/250000)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (29347077357/200000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 22, 24, 27, 29, 32, 33, 34, 35, 38, 40, 41, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 64, 65, 66, 68, 69, 70, 72, 73, 75, 77, 78, 79, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 97, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 113, 115, 116, 118, 119, 121, 124, 126] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 2,3, true⟩, [45, 64, 27, 21, 48, 37], ⟨237, false, (501597/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,5, false⟩, [46, 65, 28, 22, 84, 9, 25], ⟨357, true, (150333/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,9, false⟩, [47, 66, 29, 23, 82, 8], ⟨379, true, (19829/100000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [48, 67, 30, 24, 15, 8, 56], ⟨457, true, (201293/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,9, false⟩, [49, 68, 31, 25, 15, 8], ⟨479, true, (75513/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [50, 69, 32, 26, 15, 72, 6], ⟨567, true, (133927/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,9, true⟩, [49, 31, 16, 88, 48, 30], ⟨369, false, (419099/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [50, 5, 85, 88, 50], ⟨37, false, (226393/500000)⟩⟩]
def state6 : List Endpoint := [⟨37, false, (226393/500000)⟩, ⟨369, false, (419099/1000000)⟩, ⟨567, true, (133927/1000000)⟩, ⟨479, true, (75513/500000)⟩, ⟨457, true, (201293/1000000)⟩, ⟨379, true, (19829/100000)⟩, ⟨357, true, (150333/500000)⟩, ⟨237, false, (501597/1000000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [51, 6, 86, 89, 88, 28], ⟨79, true, (114063/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 2,5, true⟩, [52, 7, 87, 90, 55, 17], ⟨257, false, (317969/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [53, 8, 88, 91, 33, 69], ⟨157, true, (26329/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,5, false⟩, [3, 67, 86, 93, 94, 9], ⟨356, true, (204299/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,9, false⟩, [4, 68, 87, 94, 92, 9], ⟨369, true, (183271/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 0,5, false⟩, [55, 0, 22, 95, 56, 33], ⟨56, false, (545133/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [55, 66, 91, 93, 34, 67, 65], ⟨579, true, (47867/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [1, 9, 90, 93, 91, 66, 64], ⟨179, true, (124731/1000000)⟩⟩]
def state7 : List Endpoint := [⟨179, true, (124731/1000000)⟩, ⟨579, true, (47867/500000)⟩, ⟨56, false, (545133/1000000)⟩, ⟨369, true, (183271/1000000)⟩, ⟨356, true, (204299/1000000)⟩, ⟨157, true, (26329/250000)⟩, ⟨257, false, (317969/1000000)⟩, ⟨79, true, (114063/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,3,5), 6, 7,9, true⟩, [55, 4, 83, 88, 80, 13, 1], ⟨679, true, (53471/500000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [16, 73, 83, 89, 101, 30, 94], ⟨16, true, (132561/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,9, false⟩, [17, 74, 84, 90, 22, 78, 13], ⟨469, true, (113071/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,2, false⟩, [55, 36, 86, 87, 35, 34], ⟨26, true, (101191/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,1, true⟩, [56, 37, 87, 88, 55, 75], ⟨146, false, (146827/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [56, 24, 47, 89, 54, 49], ⟨169, false, (29761/62500)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,4, false⟩, [55, 6, 86, 44, 95, 84, 82], ⟨347, true, (48999/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [55, 75, 80, 0, 47, 76, 74], ⟨579, true, (49999/500000)⟩⟩]
def state8 : List Endpoint := [⟨579, true, (49999/500000)⟩, ⟨347, true, (48999/200000)⟩, ⟨169, false, (29761/62500)⟩, ⟨146, false, (146827/250000)⟩, ⟨26, true, (101191/1000000)⟩, ⟨469, true, (113071/500000)⟩, ⟨16, true, (132561/1000000)⟩, ⟨679, true, (53471/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨579, true, (49999/500000)⟩, ⟨169, false, (29761/62500)⟩, ⟨146, false, (146827/250000)⟩, ⟨26, true, (101191/1000000)⟩, ⟨469, true, (113071/500000)⟩, ⟨16, true, (132561/1000000)⟩, ⟨679, true, (53471/500000)⟩, ⟨179, true, (124731/1000000)⟩, ⟨157, true, (26329/250000)⟩, ⟨257, false, (317969/1000000)⟩, ⟨79, true, (114063/1000000)⟩, ⟨37, false, (226393/500000)⟩, ⟨369, false, (419099/1000000)⟩, ⟨567, true, (133927/1000000)⟩, ⟨457, true, (201293/1000000)⟩, ⟨379, true, (19829/100000)⟩, ⟨357, true, (150333/500000)⟩, ⟨467, true, (35073/250000)⟩, ⟨368, true, (119799/1000000)⟩, ⟨245, true, (201721/500000)⟩, ⟨123, true, (344339/1000000)⟩, ⟨29, true, (65361/200000)⟩, ⟨257, true, (2243/15625)⟩, ⟨46, true, (133487/1000000)⟩, ⟨59, true, (717/6250)⟩, ⟨126, true, (158339/1000000)⟩, ⟨149, false, (86885483/200000000)⟩, ⟨145, false, (4358427117/10000000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (183073843271/500000000000)⟩, ⟨129, false, (139777156117/250000000000)⟩, ⟨249, false, (21604586471/25000000000)⟩, ⟨124, false, (346010599/400000000)⟩, ⟨245, false, (125530983721/200000000000)⟩, ⟨123, false, (156304801323/250000000000)⟩, ⟨235, false, (360273/500000)⟩, ⟨58, false, (80789944879/100000000000)⟩, ⟨39, false, (111580355471/137500000000)⟩, ⟨35, false, (211613/250000)⟩, ⟨34, false, (197557254467/250000000000)⟩, ⟨29, false, (255435037931/500000000000)⟩, ⟨25, false, (320483564049/500000000000)⟩, ⟨24, false, (322727437747/500000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (23083087/160000000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (145739663261/250000000000)⟩, ⟨349, true, (783213451697/2750000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (5641572883/10000000000)⟩, ⟨345, true, (38387/250000)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 2, 3, 4, 5, 6, 7, 8, 13, 14, 15, 16, 17, 18, 20, 21, 22, 24, 26, 29, 31, 38, 42, 43, 44, 50, 52, 53, 54, 55, 57, 58, 59, 60, 62, 63, 64, 66, 67, 68, 69, 70, 71, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 102, 103, 105, 106, 108, 109] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [2, 43, 17, 45, 62, 25], ⟨127, true, (134967/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 0,2, false⟩, [2, 7, 8, 44, 74, 4, 22], ⟨27, true, (140809/1000000)⟩⟩, ⟨.polynomial 44, [51, 15], ⟨35, true, (733777/1000000)⟩⟩, ⟨.polynomial 45, [52, 9], ⟨39, true, (88349/125000)⟩⟩, ⟨.polynomial 46, [7, 27, 65], ⟨24, true, (163839/500000)⟩⟩, ⟨.polynomial 47, [3, 74, 27], ⟨25, true, (377361/1000000)⟩⟩, ⟨.polynomial 48, [4, 16, 63], ⟨29, true, (10871/31250)⟩⟩, ⟨.polynomial 49, [79, 12, 58], ⟨13, true, (318561/1000000)⟩⟩]
def state9 : List Endpoint := [⟨13, true, (318561/1000000)⟩, ⟨29, true, (10871/31250)⟩, ⟨25, true, (377361/1000000)⟩, ⟨24, true, (163839/500000)⟩, ⟨39, true, (88349/125000)⟩, ⟨35, true, (733777/1000000)⟩, ⟨27, true, (140809/1000000)⟩, ⟨127, true, (134967/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 50, [80, 74, 26], ⟨38, true, (305799/1000000)⟩⟩, ⟨.polynomial 1, [79, 78, 23], ⟨45, true, (387293/1000000)⟩⟩, ⟨.polynomial 51, [79, 77, 23], ⟨56, true, (319927/1000000)⟩⟩, ⟨.polynomial 52, [78, 21, 17], ⟨69, true, (62801/200000)⟩⟩, ⟨.polynomial 53, [73, 71, 29], ⟨247, true, (81573/250000)⟩⟩, ⟨.polynomial 54, [35, 12, 21], ⟨125, true, (76767/200000)⟩⟩, ⟨.polynomial 55, [64, 29, 21], ⟨139, true, (416021/1000000)⟩⟩, ⟨.polynomial 56, [58, 22, 21], ⟨169, true, (324673/1000000)⟩⟩]
def state10 : List Endpoint := [⟨169, true, (324673/1000000)⟩, ⟨139, true, (416021/1000000)⟩, ⟨125, true, (76767/200000)⟩, ⟨247, true, (81573/250000)⟩, ⟨69, true, (62801/200000)⟩, ⟨56, true, (319927/1000000)⟩, ⟨45, true, (387293/1000000)⟩, ⟨38, true, (305799/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 6, [87, 40, 12, 85, 54], ⟨79, true, (28867/250000)⟩⟩, ⟨.polynomial 57, [12, 77, 11, 78, 50], ⟨26, true, (52233/500000)⟩⟩, ⟨.polynomial 7, [80, 78, 79, 4, 51], ⟨126, true, (159703/1000000)⟩⟩, ⟨.polynomial 58, [16, 73, 10, 75, 58], ⟨358, true, (5831/40000)⟩⟩, ⟨.polynomial 59, [17, 69, 92, 36, 31], ⟨356, true, (212469/1000000)⟩⟩, ⟨.polynomial 60, [93, 36, 17, 70, 32], ⟨369, true, (185899/1000000)⟩⟩, ⟨.polynomial 61, [19, 69, 12, 2, 58], ⟨345, true, (154349/1000000)⟩⟩, ⟨.polynomial 11, [42, 67, 9, 69, 50], ⟨259, true, (41997/250000)⟩⟩]
def state11 : List Endpoint := [⟨259, true, (41997/250000)⟩, ⟨345, true, (154349/1000000)⟩, ⟨369, true, (185899/1000000)⟩, ⟨356, true, (212469/1000000)⟩, ⟨358, true, (5831/40000)⟩, ⟨126, true, (159703/1000000)⟩, ⟨26, true, (52233/500000)⟩, ⟨79, true, (28867/250000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 12, [1, 68, 76, 70, 51], ⟨359, true, (78663/500000)⟩⟩, ⟨.polynomial 14, [87, 68, 6, 70, 27], ⟨127, true, (135183/1000000)⟩⟩, ⟨.polynomial 62, [98, 10, 14, 77, 38], ⟨16, true, (5669/40000)⟩⟩, ⟨.polynomial 18, [23, 71, 95, 2, 55], ⟨59, true, (29117/250000)⟩⟩, ⟨.polynomial 63, [74, 12, 32, 72, 54], ⟨569, true, (23583/200000)⟩⟩, ⟨.polynomial 64, [29, 103, 86, 26, 5, 100, 66], ⟨257, true, (153309/1000000)⟩⟩, ⟨.polynomial 20, [7, 96, 77, 102, 84, 19, 59], ⟨46, true, (28817/200000)⟩⟩, ⟨.polynomial 22, [6, 13, 3, 96, 27, 91, 69], ⟨269, true, (27467/250000)⟩⟩]
def state12 : List Endpoint := [⟨269, true, (27467/250000)⟩, ⟨46, true, (28817/200000)⟩, ⟨257, true, (153309/1000000)⟩, ⟨569, true, (23583/200000)⟩, ⟨59, true, (29117/250000)⟩, ⟨16, true, (5669/40000)⟩, ⟨127, true, (135183/1000000)⟩, ⟨359, true, (78663/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 65, [80, 89, 76, 19, 78, 6, 41], ⟨149, true, (11073/62500)⟩⟩, ⟨.polynomial 66, [90, 25, 16, 53, 26, 83, 61], ⟨27, true, (73723/500000)⟩⟩, ⟨.polynomial 67, [40, 26, 17, 85, 22, 84, 62], ⟨67, true, (53629/500000)⟩⟩, ⟨.polynomial 25, [54, 86, 95, 90, 96, 87, 69], ⟨456, true, (115321/500000)⟩⟩, ⟨.polynomial 68, [28, 36, 21, 105, 104, 52, 73], ⟨157, true, (12139/100000)⟩⟩, ⟨.polynomial 69, [92, 43, 4, 86, 90, 80, 65], ⟨467, true, (149703/1000000)⟩⟩, ⟨.polynomial 29, [20, 7, 99], ⟨24, true, (341551/1000000)⟩⟩, ⟨.polynomial 30, [5, 108, 9], ⟨25, true, (78751/200000)⟩⟩]
def state13 : List Endpoint := [⟨25, true, (78751/200000)⟩, ⟨24, true, (341551/1000000)⟩, ⟨467, true, (149703/1000000)⟩, ⟨157, true, (12139/100000)⟩, ⟨456, true, (115321/500000)⟩, ⟨67, true, (53629/500000)⟩, ⟨27, true, (73723/500000)⟩, ⟨149, true, (11073/62500)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨25, true, (78751/200000)⟩, ⟨24, true, (341551/1000000)⟩, ⟨467, true, (149703/1000000)⟩, ⟨157, true, (12139/100000)⟩, ⟨456, true, (115321/500000)⟩, ⟨67, true, (53629/500000)⟩, ⟨27, true, (73723/500000)⟩, ⟨149, true, (11073/62500)⟩, ⟨269, true, (27467/250000)⟩, ⟨46, true, (28817/200000)⟩, ⟨257, true, (153309/1000000)⟩, ⟨569, true, (23583/200000)⟩, ⟨59, true, (29117/250000)⟩, ⟨16, true, (5669/40000)⟩, ⟨127, true, (135183/1000000)⟩, ⟨359, true, (78663/500000)⟩, ⟨259, true, (41997/250000)⟩, ⟨345, true, (154349/1000000)⟩, ⟨369, true, (185899/1000000)⟩, ⟨356, true, (212469/1000000)⟩, ⟨26, true, (52233/500000)⟩, ⟨79, true, (28867/250000)⟩, ⟨169, true, (324673/1000000)⟩, ⟨45, true, (387293/1000000)⟩, ⟨38, true, (305799/1000000)⟩, ⟨39, true, (88349/125000)⟩, ⟨35, true, (733777/1000000)⟩, ⟨579, true, (49999/500000)⟩, ⟨146, false, (146827/250000)⟩, ⟨679, true, (53471/500000)⟩, ⟨567, true, (133927/1000000)⟩, ⟨149, false, (86885483/200000000)⟩, ⟨145, false, (4358427117/10000000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (183073843271/500000000000)⟩, ⟨129, false, (139777156117/250000000000)⟩, ⟨249, false, (21604586471/25000000000)⟩, ⟨124, false, (346010599/400000000)⟩, ⟨245, false, (125530983721/200000000000)⟩, ⟨123, false, (156304801323/250000000000)⟩, ⟨235, false, (360273/500000)⟩, ⟨58, false, (80789944879/100000000000)⟩, ⟨39, false, (111580355471/137500000000)⟩, ⟨35, false, (211613/250000)⟩, ⟨34, false, (197557254467/250000000000)⟩, ⟨29, false, (255435037931/500000000000)⟩, ⟨25, false, (320483564049/500000000000)⟩, ⟨24, false, (322727437747/500000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (145739663261/250000000000)⟩, ⟨349, true, (783213451697/2750000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (5641572883/10000000000)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24, 30, 31, 36, 37, 40, 42, 46, 53, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 112, 113, 114] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 31, [6, 21, 60], ⟨29, true, (177957/500000)⟩⟩, ⟨.polynomial 32, [74, 14, 56], ⟨13, true, (13109/40000)⟩⟩, ⟨.polynomial 70, [75, 7, 55], ⟨37, true, (146629/500000)⟩⟩, ⟨.polynomial 35, [74, 8, 33], ⟨56, true, (66837/200000)⟩⟩, ⟨.polynomial 36, [9, 25, 33], ⟨69, true, (82417/250000)⟩⟩, ⟨.polynomial 37, [73, 68, 24], ⟨235, true, (398469/1000000)⟩⟩, ⟨.polynomial 39, [74, 14, 24], ⟨239, true, (388767/1000000)⟩⟩, ⟨.polynomial 40, [71, 70, 11], ⟨245, true, (208321/500000)⟩⟩]
def state14 : List Endpoint := [⟨245, true, (208321/500000)⟩, ⟨239, true, (388767/1000000)⟩, ⟨235, true, (398469/1000000)⟩, ⟨69, true, (82417/250000)⟩, ⟨56, true, (66837/200000)⟩, ⟨37, true, (146629/500000)⟩, ⟨13, true, (13109/40000)⟩, ⟨29, true, (177957/500000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 41, [72, 70, 10], ⟨247, true, (335703/1000000)⟩⟩, ⟨.polynomial 71, [19, 23, 12], ⟨125, true, (204941/500000)⟩⟩, ⟨.polynomial 43, [60, 12, 58], ⟨146, true, (335703/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [58, 75, 20, 31, 35, 77, 69], ⟨368, true, (123661/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,5, false⟩, [57, 72, 33, 18, 38, 6, 27], ⟨357, true, (9899/31250)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,9, false⟩, [58, 73, 34, 19, 38, 6], ⟨379, true, (27067/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [59, 74, 35, 20, 37, 6, 65], ⟨457, true, (54931/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [60, 75, 36, 21, 11, 78, 26], ⟨567, true, (4503/31250)⟩⟩]
def state15 : List Endpoint := [⟨567, true, (4503/31250)⟩, ⟨457, true, (54931/250000)⟩, ⟨379, true, (27067/125000)⟩, ⟨357, true, (9899/31250)⟩, ⟨368, true, (123661/1000000)⟩, ⟨146, true, (335703/1000000)⟩, ⟨125, true, (204941/500000)⟩, ⟨247, true, (335703/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 3,9, true⟩, [59, 35, 12, 89, 58, 31], ⟨369, false, (192333/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [60, 4, 88, 14, 60], ⟨37, false, (109171/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [61, 5, 89, 15, 43, 30], ⟨79, true, (59003/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 2,5, true⟩, [62, 6, 90, 16, 65, 13], ⟨257, false, (152349/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,5, true⟩, [63, 7, 91, 17, 63], ⟨357, false, (230097/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,9, true⟩, [64, 8, 92, 18, 63, 36], ⟨379, false, (193341/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,5, false⟩, [4, 75, 27, 95, 48, 9], ⟨356, true, (223733/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,9, false⟩, [5, 76, 28, 96, 48, 9], ⟨369, true, (196639/1000000)⟩⟩]
def state16 : List Endpoint := [⟨369, true, (196639/1000000)⟩, ⟨356, true, (223733/1000000)⟩, ⟨379, false, (193341/500000)⟩, ⟨357, false, (230097/500000)⟩, ⟨257, false, (152349/500000)⟩, ⟨79, true, (59003/500000)⟩, ⟨37, false, (109171/250000)⟩, ⟨369, false, (192333/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 0,5, false⟩, [66, 0, 19, 97, 67, 36], ⟨56, false, (132747/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 0,1, true⟩, [67, 1, 20, 98, 23, 95], ⟨16, true, (28759/200000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [1, 10, 31, 97, 96, 75, 48], ⟨179, true, (16697/125000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 7,9, true⟩, [67, 4, 90, 95, 87, 13, 54], ⟨679, true, (109847/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,2, false⟩, [66, 32, 91, 92, 29, 28], ⟨26, true, (2179/20000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [67, 33, 92, 93, 94, 19], ⟨126, true, (81781/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [67, 19, 0, 94, 65, 61], ⟨169, false, (14857/31250)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [68, 81, 45, 22, 47, 82, 80], ⟨579, true, (50531/500000)⟩⟩]
def state17 : List Endpoint := [⟨579, true, (50531/500000)⟩, ⟨169, false, (14857/31250)⟩, ⟨126, true, (81781/500000)⟩, ⟨26, true, (2179/20000)⟩, ⟨679, true, (109847/1000000)⟩, ⟨179, true, (16697/125000)⟩, ⟨16, true, (28759/200000)⟩, ⟨56, false, (132747/250000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [60, 80, 34, 82, 97, 2], ⟨127, true, (67897/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 0,2, false⟩, [2, 5, 6, 81, 107, 4, 32], ⟨27, true, (148911/1000000)⟩⟩, ⟨.polynomial 44, [87, 18], ⟨35, true, (371973/500000)⟩⟩, ⟨.polynomial 45, [88, 7], ⟨39, true, (709697/1000000)⟩⟩, ⟨.polynomial 46, [7, 45, 100], ⟨24, true, (69207/200000)⟩⟩, ⟨.polynomial 47, [3, 108, 47], ⟨25, true, (19761/50000)⟩⟩, ⟨.polynomial 49, [111, 12, 93], ⟨13, true, (65959/200000)⟩⟩, ⟨.polynomial 50, [112, 108, 27], ⟨38, true, (309661/1000000)⟩⟩]
def state18 : List Endpoint := [⟨38, true, (309661/1000000)⟩, ⟨13, true, (65959/200000)⟩, ⟨25, true, (19761/50000)⟩, ⟨24, true, (69207/200000)⟩, ⟨39, true, (709697/1000000)⟩, ⟨35, true, (371973/500000)⟩, ⟨27, true, (148911/1000000)⟩, ⟨127, true, (67897/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨38, true, (309661/1000000)⟩, ⟨13, true, (65959/200000)⟩, ⟨25, true, (19761/50000)⟩, ⟨24, true, (69207/200000)⟩, ⟨39, true, (709697/1000000)⟩, ⟨35, true, (371973/500000)⟩, ⟨127, true, (67897/500000)⟩, ⟨579, true, (50531/500000)⟩, ⟨679, true, (109847/1000000)⟩, ⟨179, true, (16697/125000)⟩, ⟨369, true, (196639/1000000)⟩, ⟨379, false, (193341/500000)⟩, ⟨357, false, (230097/500000)⟩, ⟨257, false, (152349/500000)⟩, ⟨79, true, (59003/500000)⟩, ⟨37, false, (109171/250000)⟩, ⟨369, false, (192333/500000)⟩, ⟨567, true, (4503/31250)⟩, ⟨457, true, (54931/250000)⟩, ⟨379, true, (27067/125000)⟩, ⟨357, true, (9899/31250)⟩, ⟨247, true, (335703/1000000)⟩, ⟨245, true, (208321/500000)⟩, ⟨37, true, (146629/500000)⟩, ⟨157, true, (12139/100000)⟩, ⟨456, true, (115321/500000)⟩, ⟨67, true, (53629/500000)⟩, ⟨149, true, (11073/62500)⟩, ⟨269, true, (27467/250000)⟩, ⟨257, true, (153309/1000000)⟩, ⟨59, true, (29117/250000)⟩, ⟨345, true, (154349/1000000)⟩, ⟨146, false, (146827/250000)⟩, ⟨149, false, (86885483/200000000)⟩, ⟨145, false, (4358427117/10000000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (183073843271/500000000000)⟩, ⟨249, false, (21604586471/25000000000)⟩, ⟨124, false, (346010599/400000000)⟩, ⟨245, false, (125530983721/200000000000)⟩, ⟨123, false, (156304801323/250000000000)⟩, ⟨235, false, (360273/500000)⟩, ⟨58, false, (80789944879/100000000000)⟩, ⟨39, false, (111580355471/137500000000)⟩, ⟨35, false, (211613/250000)⟩, ⟨34, false, (197557254467/250000000000)⟩, ⟨29, false, (255435037931/500000000000)⟩, ⟨25, false, (320483564049/500000000000)⟩, ⟨24, false, (322727437747/500000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (145739663261/250000000000)⟩, ⟨349, true, (783213451697/2750000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (5641572883/10000000000)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 7, 8, 12, 13, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 31, 32, 37, 43, 44, 45, 47, 48, 50, 52, 57, 68, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 115] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 1, [73, 72, 18], ⟨45, true, (101431/250000)⟩⟩, ⟨.polynomial 51, [73, 27, 18], ⟨56, true, (172177/500000)⟩⟩, ⟨.polynomial 52, [28, 16, 10], ⟨69, true, (335111/1000000)⟩⟩, ⟨.polynomial 72, [72, 31, 13], ⟨239, true, (399507/1000000)⟩⟩, ⟨.polynomial 54, [33, 10, 28], ⟨125, true, (410493/1000000)⟩⟩, ⟨.polynomial 55, [60, 24, 14], ⟨139, true, (55389/125000)⟩⟩, ⟨.polynomial 73, [30, 23, 55], ⟨156, true, (179243/500000)⟩⟩, ⟨.polynomial 56, [56, 16, 15], ⟨169, true, (336423/1000000)⟩⟩]
def state19 : List Endpoint := [⟨169, true, (336423/1000000)⟩, ⟨156, true, (179243/500000)⟩, ⟨139, true, (55389/125000)⟩, ⟨125, true, (410493/1000000)⟩, ⟨239, true, (399507/1000000)⟩, ⟨69, true, (335111/1000000)⟩, ⟨56, true, (172177/500000)⟩, ⟨45, true, (101431/250000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 6, [31, 38, 12, 80, 52], ⟨79, true, (4733/40000)⟩⟩, ⟨.polynomial 57, [12, 73, 11, 74, 48], ⟨26, true, (13729/125000)⟩⟩, ⟨.polynomial 7, [76, 74, 75, 5, 49], ⟨126, true, (163653/1000000)⟩⟩, ⟨.polynomial 58, [16, 70, 11, 42, 56], ⟨358, true, (37009/250000)⟩⟩, ⟨.polynomial 59, [17, 66, 86, 32, 27], ⟨356, true, (112949/500000)⟩⟩, ⟨.polynomial 60, [87, 32, 17, 67, 28], ⟨369, true, (98629/500000)⟩⟩, ⟨.polynomial 74, [36, 41, 80, 66, 51], ⟨145, true, (80051/500000)⟩⟩, ⟨.polynomial 61, [20, 68, 14, 3, 57], ⟨345, true, (159981/1000000)⟩⟩]
def state20 : List Endpoint := [⟨345, true, (159981/1000000)⟩, ⟨145, true, (80051/500000)⟩, ⟨369, true, (98629/500000)⟩, ⟨356, true, (112949/500000)⟩, ⟨358, true, (37009/250000)⟩, ⟨126, true, (163653/1000000)⟩, ⟨26, true, (13729/125000)⟩, ⟨79, true, (4733/40000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 11, [38, 66, 11, 68, 50], ⟨259, true, (176493/1000000)⟩⟩, ⟨.polynomial 12, [1, 67, 74, 69, 51], ⟨359, true, (2477/15625)⟩⟩, ⟨.polynomial 75, [43, 68, 70, 11, 52], ⟨569, true, (125707/1000000)⟩⟩, ⟨.polynomial 14, [85, 68, 8, 70, 51], ⟨127, true, (135809/1000000)⟩⟩, ⟨.polynomial 62, [94, 12, 17, 76, 36], ⟨16, true, (32471/200000)⟩⟩, ⟨.polynomial 15, [44, 82, 12, 89, 32], ⟨27, true, (31181/200000)⟩⟩, ⟨.polynomial 18, [26, 72, 93, 4, 57], ⟨59, true, (117021/1000000)⟩⟩, ⟨.polynomial 64, [30, 98, 84, 28, 6, 46, 66], ⟨257, true, (80311/500000)⟩⟩]
def state21 : List Endpoint := [⟨257, true, (80311/500000)⟩, ⟨59, true, (117021/1000000)⟩, ⟨27, true, (31181/200000)⟩, ⟨16, true, (32471/200000)⟩, ⟨127, true, (135809/1000000)⟩, ⟨569, true, (125707/1000000)⟩, ⟨359, true, (2477/15625)⟩, ⟨259, true, (176493/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 20, [8, 94, 77, 98, 83, 22, 60], ⟨46, true, (3793/25000)⟩⟩, ⟨.polynomial 22, [7, 15, 2, 94, 29, 89, 69], ⟨269, true, (111401/1000000)⟩⟩, ⟨.polynomial 65, [11, 87, 76, 47, 78, 6, 39], ⟨149, true, (192781/1000000)⟩⟩, ⟨.polynomial 76, [39, 73, 32, 88, 99, 23, 50], ⟨259, false, (219531/500000)⟩⟩, ⟨.polynomial 67, [36, 29, 19, 84, 25, 83, 63], ⟨67, true, (56809/500000)⟩⟩, ⟨.polynomial 25, [51, 85, 93, 89, 94, 86, 69], ⟨456, true, (46521/200000)⟩⟩, ⟨.polynomial 68, [31, 37, 24, 102, 101, 50, 73], ⟨157, true, (128157/1000000)⟩⟩, ⟨.polynomial 69, [91, 39, 4, 85, 89, 80, 66], ⟨467, true, (154183/1000000)⟩⟩]
def state22 : List Endpoint := [⟨467, true, (154183/1000000)⟩, ⟨157, true, (128157/1000000)⟩, ⟨456, true, (46521/200000)⟩, ⟨67, true, (56809/500000)⟩, ⟨259, false, (219531/500000)⟩, ⟨149, true, (192781/1000000)⟩, ⟨269, true, (111401/1000000)⟩, ⟨46, true, (3793/25000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨467, true, (154183/1000000)⟩, ⟨157, true, (128157/1000000)⟩, ⟨456, true, (46521/200000)⟩, ⟨67, true, (56809/500000)⟩, ⟨259, false, (219531/500000)⟩, ⟨269, true, (111401/1000000)⟩, ⟨46, true, (3793/25000)⟩, ⟨257, true, (80311/500000)⟩, ⟨59, true, (117021/1000000)⟩, ⟨27, true, (31181/200000)⟩, ⟨16, true, (32471/200000)⟩, ⟨127, true, (135809/1000000)⟩, ⟨569, true, (125707/1000000)⟩, ⟨359, true, (2477/15625)⟩, ⟨259, true, (176493/1000000)⟩, ⟨345, true, (159981/1000000)⟩, ⟨145, true, (80051/500000)⟩, ⟨369, true, (98629/500000)⟩, ⟨356, true, (112949/500000)⟩, ⟨26, true, (13729/125000)⟩, ⟨79, true, (4733/40000)⟩, ⟨169, true, (336423/1000000)⟩, ⟨45, true, (101431/250000)⟩, ⟨38, true, (309661/1000000)⟩, ⟨39, true, (709697/1000000)⟩, ⟨35, true, (371973/500000)⟩, ⟨579, true, (50531/500000)⟩, ⟨679, true, (109847/1000000)⟩, ⟨567, true, (4503/31250)⟩, ⟨149, false, (86885483/200000000)⟩, ⟨145, false, (4358427117/10000000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (183073843271/500000000000)⟩, ⟨124, false, (346010599/400000000)⟩, ⟨245, false, (125530983721/200000000000)⟩, ⟨123, false, (156304801323/250000000000)⟩, ⟨235, false, (360273/500000)⟩, ⟨58, false, (80789944879/100000000000)⟩, ⟨39, false, (111580355471/137500000000)⟩, ⟨35, false, (211613/250000)⟩, ⟨34, false, (197557254467/250000000000)⟩, ⟨29, false, (255435037931/500000000000)⟩, ⟨25, false, (320483564049/500000000000)⟩, ⟨24, false, (322727437747/500000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (145739663261/250000000000)⟩, ⟨349, true, (783213451697/2750000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (5641572883/10000000000)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24, 31, 32, 36, 37, 39, 40, 49, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 29, [19, 6, 60], ⟨24, true, (44319/125000)⟩⟩, ⟨.polynomial 30, [10, 68, 8], ⟨25, true, (409527/1000000)⟩⟩, ⟨.polynomial 32, [71, 12, 53], ⟨13, true, (69671/200000)⟩⟩, ⟨.polynomial 70, [72, 6, 52], ⟨37, true, (149809/500000)⟩⟩, ⟨.polynomial 35, [71, 7, 32], ⟨56, true, (175357/500000)⟩⟩, ⟨.polynomial 36, [8, 25, 32], ⟨69, true, (34179/100000)⟩⟩, ⟨.polynomial 37, [70, 65, 24], ⟨235, true, (205949/500000)⟩⟩, ⟨.polynomial 39, [71, 12, 24], ⟨239, true, (401659/1000000)⟩⟩]
def state23 : List Endpoint := [⟨239, true, (401659/1000000)⟩, ⟨235, true, (205949/500000)⟩, ⟨69, true, (34179/100000)⟩, ⟨56, true, (175357/500000)⟩, ⟨37, true, (149809/500000)⟩, ⟨13, true, (69671/200000)⟩, ⟨25, true, (409527/1000000)⟩, ⟨24, true, (44319/125000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 40, [68, 67, 10], ⟨245, true, (83721/200000)⟩⟩, ⟨.polynomial 41, [69, 67, 9], ⟨247, true, (340183/1000000)⟩⟩, ⟨.polynomial 71, [17, 21, 11], ⟨125, true, (106147/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [54, 71, 17, 30, 34, 73, 65], ⟨368, true, (124217/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,5, false⟩, [53, 68, 32, 21, 37, 5, 25], ⟨357, true, (323783/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,9, false⟩, [54, 69, 33, 22, 37, 5], ⟨379, true, (8889/40000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [55, 70, 34, 23, 36, 5, 61], ⟨457, true, (225343/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [56, 71, 35, 24, 10, 74, 27], ⟨567, true, (18737/125000)⟩⟩]
def state24 : List Endpoint := [⟨567, true, (18737/125000)⟩, ⟨457, true, (225343/1000000)⟩, ⟨379, true, (8889/40000)⟩, ⟨357, true, (323783/1000000)⟩, ⟨368, true, (124217/1000000)⟩, ⟨125, true, (106147/250000)⟩, ⟨247, true, (340183/1000000)⟩, ⟨245, true, (83721/200000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 3,9, true⟩, [55, 34, 11, 85, 54, 29], ⟨369, false, (23043/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [56, 4, 84, 13, 56], ⟨37, false, (429669/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [57, 5, 85, 14, 42, 26], ⟨79, true, (29849/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 2,5, true⟩, [58, 6, 86, 15, 61, 12], ⟨257, false, (149203/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,5, true⟩, [59, 7, 87, 16, 59], ⟨357, false, (226917/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,5, false⟩, [3, 70, 24, 90, 46, 8], ⟨356, true, (46221/200000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,9, false⟩, [4, 71, 25, 91, 46, 8], ⟨369, true, (20171/100000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 0,5, false⟩, [61, 0, 17, 92, 62, 31], ⟨56, false, (131409/250000)⟩⟩]
def state25 : List Endpoint := [⟨56, false, (131409/250000)⟩, ⟨369, true, (20171/100000)⟩, ⟨356, true, (46221/200000)⟩, ⟨357, false, (226917/500000)⟩, ⟨257, false, (149203/500000)⟩, ⟨79, true, (29849/250000)⟩, ⟨37, false, (429669/1000000)⟩, ⟨369, false, (23043/62500)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [0, 8, 27, 91, 90, 69, 45], ⟨179, true, (34017/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 7,9, true⟩, [61, 3, 84, 89, 81, 11, 51], ⟨679, true, (110719/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,2, false⟩, [60, 28, 85, 86, 25, 24], ⟨26, true, (56607/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [61, 29, 86, 87, 88, 16], ⟨126, true, (165741/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,1, true⟩, [62, 30, 87, 88, 61, 44], ⟨146, false, (292481/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [62, 75, 40, 19, 43, 76, 74], ⟨579, true, (12747/125000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [1, 74, 30, 76, 91, 2], ⟨127, true, (27337/200000)⟩⟩, ⟨.polynomial 44, [80, 15], ⟨35, true, (374873/500000)⟩⟩]
def state26 : List Endpoint := [⟨35, true, (374873/500000)⟩, ⟨127, true, (27337/200000)⟩, ⟨579, true, (12747/125000)⟩, ⟨146, false, (292481/500000)⟩, ⟨126, true, (165741/1000000)⟩, ⟨26, true, (56607/500000)⟩, ⟨679, true, (110719/1000000)⟩, ⟨179, true, (34017/250000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 45, [81, 6], ⟨39, true, (710569/1000000)⟩⟩, ⟨.polynomial 46, [6, 39, 93], ⟨24, true, (178967/500000)⟩⟩, ⟨.polynomial 50, [103, 99, 22], ⟨38, true, (310217/1000000)⟩⟩, ⟨.polynomial 1, [103, 102, 20], ⟨45, true, (411343/1000000)⟩⟩, ⟨.polynomial 51, [103, 39, 20], ⟨56, true, (178257/500000)⟩⟩, ⟨.polynomial 52, [40, 18, 11], ⟨69, true, (343733/1000000)⟩⟩, ⟨.polynomial 72, [102, 43, 15], ⟨239, true, (406111/1000000)⟩⟩, ⟨.polynomial 54, [46, 8, 40], ⟨125, true, (53183/125000)⟩⟩]
def state27 : List Endpoint := [⟨125, true, (53183/125000)⟩, ⟨239, true, (406111/1000000)⟩, ⟨69, true, (343733/1000000)⟩, ⟨56, true, (178257/500000)⟩, ⟨45, true, (411343/1000000)⟩, ⟨38, true, (310217/1000000)⟩, ⟨24, true, (178967/500000)⟩, ⟨39, true, (710569/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨125, true, (53183/125000)⟩, ⟨239, true, (406111/1000000)⟩, ⟨69, true, (343733/1000000)⟩, ⟨56, true, (178257/500000)⟩, ⟨45, true, (411343/1000000)⟩, ⟨38, true, (310217/1000000)⟩, ⟨24, true, (178967/500000)⟩, ⟨39, true, (710569/1000000)⟩, ⟨35, true, (374873/500000)⟩, ⟨579, true, (12747/125000)⟩, ⟨146, false, (292481/500000)⟩, ⟨679, true, (110719/1000000)⟩, ⟨179, true, (34017/250000)⟩, ⟨357, false, (226917/500000)⟩, ⟨257, false, (149203/500000)⟩, ⟨37, false, (429669/1000000)⟩, ⟨369, false, (23043/62500)⟩, ⟨567, true, (18737/125000)⟩, ⟨379, true, (8889/40000)⟩, ⟨357, true, (323783/1000000)⟩, ⟨247, true, (340183/1000000)⟩, ⟨245, true, (83721/200000)⟩, ⟨37, true, (149809/500000)⟩, ⟨13, true, (69671/200000)⟩, ⟨25, true, (409527/1000000)⟩, ⟨157, true, (128157/1000000)⟩, ⟨456, true, (46521/200000)⟩, ⟨259, false, (219531/500000)⟩, ⟨257, true, (80311/500000)⟩, ⟨59, true, (117021/1000000)⟩, ⟨345, true, (159981/1000000)⟩, ⟨149, false, (86885483/200000000)⟩, ⟨145, false, (4358427117/10000000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (183073843271/500000000000)⟩, ⟨124, false, (346010599/400000000)⟩, ⟨245, false, (125530983721/200000000000)⟩, ⟨123, false, (156304801323/250000000000)⟩, ⟨235, false, (360273/500000)⟩, ⟨58, false, (80789944879/100000000000)⟩, ⟨39, false, (111580355471/137500000000)⟩, ⟨35, false, (211613/250000)⟩, ⟨34, false, (197557254467/250000000000)⟩, ⟨29, false, (255435037931/500000000000)⟩, ⟨25, false, (320483564049/500000000000)⟩, ⟨24, false, (322727437747/500000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (145739663261/250000000000)⟩, ⟨349, true, (783213451697/2750000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (5641572883/10000000000)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 14, 15, 19, 20, 22, 23, 24, 26, 27, 30, 31, 36, 37, 38, 41, 42, 44, 47, 48, 55, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 55, [52, 18, 12], ⟨139, true, (451293/1000000)⟩⟩, ⟨.polynomial 73, [26, 18, 47], ⟨156, true, (371053/1000000)⟩⟩, ⟨.polynomial 56, [48, 14, 13], ⟨169, true, (339787/1000000)⟩⟩, ⟨.polynomial 6, [25, 32, 10, 72, 44], ⟨79, true, (29873/250000)⟩⟩, ⟨.polynomial 57, [10, 65, 28, 66, 40], ⟨26, true, (22743/200000)⟩⟩, ⟨.polynomial 7, [68, 66, 67, 5, 41], ⟨126, true, (165871/1000000)⟩⟩, ⟨.polynomial 58, [14, 62, 11, 36, 48], ⟨358, true, (75519/500000)⟩⟩, ⟨.polynomial 59, [15, 58, 78, 26, 22], ⟨356, true, (5809/25000)⟩⟩]
def state28 : List Endpoint := [⟨356, true, (5809/25000)⟩, ⟨358, true, (75519/500000)⟩, ⟨126, true, (165871/1000000)⟩, ⟨26, true, (22743/200000)⟩, ⟨79, true, (29873/250000)⟩, ⟨169, true, (339787/1000000)⟩, ⟨156, true, (371053/1000000)⟩, ⟨139, true, (451293/1000000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 60, [79, 26, 15, 59, 23], ⟨369, true, (201899/1000000)⟩⟩, ⟨.polynomial 61, [17, 59, 13, 2, 48], ⟨345, true, (81603/500000)⟩⟩, ⟨.polynomial 11, [31, 57, 10, 59, 42], ⟨259, true, (180107/1000000)⟩⟩, ⟨.polynomial 11, [32, 58, 11, 60, 38], ⟨145, true, (89393/500000)⟩⟩, ⟨.polynomial 12, [2, 59, 66, 61, 44], ⟨359, true, (9951/62500)⟩⟩, ⟨.polynomial 75, [39, 60, 62, 11, 45], ⟨569, true, (16101/125000)⟩⟩, ⟨.polynomial 14, [77, 60, 8, 62, 24], ⟨127, true, (68353/500000)⟩⟩, ⟨.polynomial 62, [86, 12, 17, 68, 31], ⟨16, true, (34483/200000)⟩⟩]
def state29 : List Endpoint := [⟨16, true, (34483/200000)⟩, ⟨127, true, (68353/500000)⟩, ⟨569, true, (16101/125000)⟩, ⟨359, true, (9951/62500)⟩, ⟨145, true, (89393/500000)⟩, ⟨259, true, (180107/1000000)⟩, ⟨345, true, (81603/500000)⟩, ⟨369, true, (201899/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 77, [38, 44, 85, 81, 29], ⟨27, true, (81607/500000)⟩⟩, ⟨.polynomial 18, [24, 64, 85, 4, 50], ⟨59, true, (117231/1000000)⟩⟩, ⟨.polynomial 64, [27, 90, 76, 26, 7, 40, 58], ⟨257, true, (164109/1000000)⟩⟩, ⟨.polynomial 20, [9, 86, 69, 90, 75, 22, 53], ⟨46, true, (38907/250000)⟩⟩, ⟨.polynomial 22, [7, 15, 2, 86, 27, 81, 61], ⟨269, true, (5617/50000)⟩⟩, ⟨.polynomial 65, [9, 79, 68, 41, 70, 6, 35], ⟨149, true, (40869/200000)⟩⟩, ⟨.polynomial 76, [35, 65, 30, 80, 91, 23, 44], ⟨259, false, (415047/1000000)⟩⟩, ⟨.polynomial 67, [34, 46, 19, 76, 25, 75, 56], ⟨67, true, (29583/250000)⟩⟩]
def state30 : List Endpoint := [⟨67, true, (29583/250000)⟩, ⟨259, false, (415047/1000000)⟩, ⟨149, true, (40869/200000)⟩, ⟨269, true, (5617/50000)⟩, ⟨46, true, (38907/250000)⟩, ⟨257, true, (164109/1000000)⟩, ⟨59, true, (117231/1000000)⟩, ⟨27, true, (81607/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 25, [45, 77, 85, 81, 86, 78, 61], ⟨456, true, (232897/1000000)⟩⟩, ⟨.polynomial 68, [48, 34, 24, 94, 93, 44, 65], ⟨157, true, (66301/500000)⟩⟩, ⟨.polynomial 69, [83, 37, 4, 77, 81, 72, 59], ⟨467, true, (78227/500000)⟩⟩, ⟨.polynomial 78, [33, 36, 48, 23, 31, 85, 71], ⟨479, true, (194667/1000000)⟩⟩, ⟨.polynomial 29, [23, 8, 90], ⟨24, true, (362343/1000000)⟩⟩, ⟨.polynomial 30, [12, 98, 10], ⟨25, true, (420323/1000000)⟩⟩, ⟨.polynomial 79, [71, 101, 22], ⟨56, false, (130273/250000)⟩⟩, ⟨.polynomial 32, [102, 15, 84], ⟨13, true, (71683/200000)⟩⟩]
def state31 : List Endpoint := [⟨13, true, (71683/200000)⟩, ⟨56, false, (130273/250000)⟩, ⟨25, true, (420323/1000000)⟩, ⟨24, true, (362343/1000000)⟩, ⟨479, true, (194667/1000000)⟩, ⟨467, true, (78227/500000)⟩, ⟨157, true, (66301/500000)⟩, ⟨456, true, (232897/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 70, [103, 8, 83], ⟨37, true, (76083/250000)⟩⟩, ⟨.polynomial 34, [103, 29, 5], ⟨49, true, (407159/1000000)⟩⟩, ⟨.polynomial 35, [103, 10, 51], ⟨56, true, (90307/250000)⟩⟩, ⟨.polynomial 37, [101, 96, 27], ⟨235, true, (10459/25000)⟩⟩, ⟨.polynomial 39, [102, 15, 27], ⟨239, true, (407239/1000000)⟩⟩, ⟨.polynomial 40, [99, 98, 12], ⟨245, true, (418897/1000000)⟩⟩, ⟨.polynomial 41, [100, 98, 11], ⟨247, true, (171227/500000)⟩⟩, ⟨.polynomial 71, [20, 24, 13], ⟨125, true, (433417/1000000)⟩⟩]
def state32 : List Endpoint := [⟨125, true, (433417/1000000)⟩, ⟨247, true, (171227/500000)⟩, ⟨245, true, (418897/1000000)⟩, ⟨239, true, (407239/1000000)⟩, ⟨235, true, (10459/25000)⟩, ⟨56, true, (90307/250000)⟩, ⟨49, true, (407159/1000000)⟩, ⟨37, true, (76083/250000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨125, true, (433417/1000000)⟩, ⟨247, true, (171227/500000)⟩, ⟨245, true, (418897/1000000)⟩, ⟨239, true, (407239/1000000)⟩, ⟨235, true, (10459/25000)⟩, ⟨56, true, (90307/250000)⟩, ⟨49, true, (407159/1000000)⟩, ⟨37, true, (76083/250000)⟩, ⟨13, true, (71683/200000)⟩, ⟨56, false, (130273/250000)⟩, ⟨25, true, (420323/1000000)⟩, ⟨24, true, (362343/1000000)⟩, ⟨479, true, (194667/1000000)⟩, ⟨467, true, (78227/500000)⟩, ⟨157, true, (66301/500000)⟩, ⟨456, true, (232897/1000000)⟩, ⟨67, true, (29583/250000)⟩, ⟨259, false, (415047/1000000)⟩, ⟨269, true, (5617/50000)⟩, ⟨46, true, (38907/250000)⟩, ⟨257, true, (164109/1000000)⟩, ⟨59, true, (117231/1000000)⟩, ⟨27, true, (81607/500000)⟩, ⟨127, true, (68353/500000)⟩, ⟨569, true, (16101/125000)⟩, ⟨359, true, (9951/62500)⟩, ⟨145, true, (89393/500000)⟩, ⟨259, true, (180107/1000000)⟩, ⟨345, true, (81603/500000)⟩, ⟨356, true, (5809/25000)⟩, ⟨26, true, (22743/200000)⟩, ⟨79, true, (29873/250000)⟩, ⟨169, true, (339787/1000000)⟩, ⟨45, true, (411343/1000000)⟩, ⟨38, true, (310217/1000000)⟩, ⟨39, true, (710569/1000000)⟩, ⟨35, true, (374873/500000)⟩, ⟨579, true, (12747/125000)⟩, ⟨149, false, (86885483/200000000)⟩, ⟨145, false, (4358427117/10000000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (183073843271/500000000000)⟩, ⟨124, false, (346010599/400000000)⟩, ⟨245, false, (125530983721/200000000000)⟩, ⟨123, false, (156304801323/250000000000)⟩, ⟨235, false, (360273/500000)⟩, ⟨58, false, (80789944879/100000000000)⟩, ⟨39, false, (111580355471/137500000000)⟩, ⟨35, false, (211613/250000)⟩, ⟨34, false, (197557254467/250000000000)⟩, ⟨29, false, (255435037931/500000000000)⟩, ⟨25, false, (320483564049/500000000000)⟩, ⟨24, false, (322727437747/500000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (145739663261/250000000000)⟩, ⟨349, true, (783213451697/2750000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (5641572883/10000000000)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 25, 26, 27, 28, 29, 30, 32, 35, 36, 37, 44, 45, 47, 48, 49, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [52, 69, 19, 30, 34, 71, 63], ⟨368, true, (124297/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,5, false⟩, [51, 66, 32, 23, 37, 5, 26], ⟨357, true, (327331/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,9, false⟩, [52, 67, 33, 24, 37, 5], ⟨379, true, (112303/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [53, 68, 34, 25, 36, 5, 59], ⟨457, true, (113589/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [54, 69, 35, 26, 9, 72, 28], ⟨567, true, (38317/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,9, true⟩, [53, 34, 10, 83, 52, 30], ⟨369, false, (358533/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [54, 4, 82, 13, 54], ⟨37, false, (426121/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [55, 5, 83, 14, 42, 28], ⟨79, true, (120219/1000000)⟩⟩]
def state33 : List Endpoint := [⟨79, true, (120219/1000000)⟩, ⟨37, false, (426121/1000000)⟩, ⟨369, false, (358533/1000000)⟩, ⟨567, true, (38317/250000)⟩, ⟨457, true, (113589/500000)⟩, ⟨379, true, (112303/500000)⟩, ⟨357, true, (327331/1000000)⟩, ⟨368, true, (124297/1000000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 2,5, true⟩, [56, 6, 84, 15, 59, 12], ⟨257, false, (294127/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,5, true⟩, [57, 7, 85, 16, 57], ⟨357, false, (2807/6250)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,5, false⟩, [3, 68, 26, 88, 46, 8], ⟨356, true, (235069/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,9, false⟩, [4, 69, 27, 89, 46, 8], ⟨369, true, (204099/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,9, false⟩, [5, 70, 28, 90, 18, 74, 24], ⟨469, true, (266073/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [22, 8, 29, 89, 88, 67, 45], ⟨179, true, (34261/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 7,9, true⟩, [59, 3, 82, 87, 79, 11, 51], ⟨679, true, (13893/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,2, false⟩, [58, 30, 83, 84, 26, 25], ⟨26, true, (1812/15625)⟩⟩]
def state34 : List Endpoint := [⟨26, true, (1812/15625)⟩, ⟨679, true, (13893/125000)⟩, ⟨179, true, (34261/250000)⟩, ⟨469, true, (266073/1000000)⟩, ⟨369, true, (204099/1000000)⟩, ⟨356, true, (235069/1000000)⟩, ⟨357, false, (2807/6250)⟩, ⟨257, false, (294127/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [59, 31, 84, 85, 86, 16], ⟨126, true, (3341/20000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,1, true⟩, [60, 32, 85, 86, 59, 43], ⟨146, false, (582193/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [60, 73, 41, 19, 45, 74, 72], ⟨579, true, (25591/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [1, 72, 32, 74, 89, 2], ⟨127, true, (17193/125000)⟩⟩, ⟨.polynomial 44, [78, 15], ⟨35, true, (376559/500000)⟩⟩, ⟨.polynomial 45, [79, 6], ⟨39, true, (355497/500000)⟩⟩, ⟨.polynomial 46, [6, 41, 91], ⟨24, true, (91149/250000)⟩⟩, ⟨.polynomial 50, [101, 97, 22], ⟨38, true, (310297/1000000)⟩⟩]
def state35 : List Endpoint := [⟨38, true, (310297/1000000)⟩, ⟨24, true, (91149/250000)⟩, ⟨39, true, (355497/500000)⟩, ⟨35, true, (376559/500000)⟩, ⟨127, true, (17193/125000)⟩, ⟨579, true, (25591/250000)⟩, ⟨146, false, (582193/1000000)⟩, ⟨126, true, (3341/20000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 1, [101, 100, 20], ⟨45, true, (206589/500000)⟩⟩, ⟨.polynomial 51, [101, 41, 20], ⟨56, true, (1823/5000)⟩⟩, ⟨.polynomial 52, [42, 18, 11], ⟨69, true, (69939/200000)⟩⟩, ⟨.polynomial 72, [100, 45, 15], ⟨239, true, (409439/1000000)⟩⟩, ⟨.polynomial 54, [48, 8, 42], ⟨125, true, (86851/200000)⟩⟩, ⟨.polynomial 55, [88, 26, 15], ⟨139, true, (9093/20000)⟩⟩, ⟨.polynomial 73, [44, 25, 83], ⟨156, true, (37887/100000)⟩⟩, ⟨.polynomial 56, [84, 17, 16], ⟨169, true, (85297/250000)⟩⟩]
def state36 : List Endpoint := [⟨169, true, (85297/250000)⟩, ⟨156, true, (37887/100000)⟩, ⟨139, true, (9093/20000)⟩, ⟨125, true, (86851/200000)⟩, ⟨239, true, (409439/1000000)⟩, ⟨69, true, (69939/200000)⟩, ⟨56, true, (1823/5000)⟩, ⟨45, true, (206589/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨169, true, (85297/250000)⟩, ⟨156, true, (37887/100000)⟩, ⟨139, true, (9093/20000)⟩, ⟨125, true, (86851/200000)⟩, ⟨239, true, (409439/1000000)⟩, ⟨69, true, (69939/200000)⟩, ⟨56, true, (1823/5000)⟩, ⟨45, true, (206589/500000)⟩, ⟨38, true, (310297/1000000)⟩, ⟨24, true, (91149/250000)⟩, ⟨39, true, (355497/500000)⟩, ⟨35, true, (376559/500000)⟩, ⟨579, true, (25591/250000)⟩, ⟨146, false, (582193/1000000)⟩, ⟨679, true, (13893/125000)⟩, ⟨469, true, (266073/1000000)⟩, ⟨357, false, (2807/6250)⟩, ⟨257, false, (294127/1000000)⟩, ⟨37, false, (426121/1000000)⟩, ⟨369, false, (358533/1000000)⟩, ⟨567, true, (38317/250000)⟩, ⟨379, true, (112303/500000)⟩, ⟨357, true, (327331/1000000)⟩, ⟨247, true, (171227/500000)⟩, ⟨245, true, (418897/1000000)⟩, ⟨37, true, (76083/250000)⟩, ⟨13, true, (71683/200000)⟩, ⟨25, true, (420323/1000000)⟩, ⟨456, true, (232897/1000000)⟩, ⟨259, false, (415047/1000000)⟩, ⟨257, true, (164109/1000000)⟩, ⟨59, true, (117231/1000000)⟩, ⟨345, true, (81603/500000)⟩, ⟨149, false, (86885483/200000000)⟩, ⟨145, false, (4358427117/10000000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (183073843271/500000000000)⟩, ⟨124, false, (346010599/400000000)⟩, ⟨245, false, (125530983721/200000000000)⟩, ⟨123, false, (156304801323/250000000000)⟩, ⟨235, false, (360273/500000)⟩, ⟨58, false, (80789944879/100000000000)⟩, ⟨39, false, (111580355471/137500000000)⟩, ⟨35, false, (211613/250000)⟩, ⟨34, false, (197557254467/250000000000)⟩, ⟨29, false, (255435037931/500000000000)⟩, ⟨25, false, (320483564049/500000000000)⟩, ⟨24, false, (322727437747/500000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (145739663261/250000000000)⟩, ⟨349, true, (783213451697/2750000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (5641572883/10000000000)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 17, 19, 22, 23, 25, 26, 27, 29, 30, 33, 34, 39, 40, 42, 47, 49, 52, 53, 60, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.polynomial 80, [11, 70, 26, 31, 42], ⟨15, true, (138087/1000000)⟩⟩, ⟨.polynomial 6, [26, 32, 11, 72, 44], ⟨79, true, (60133/500000)⟩⟩, ⟨.polynomial 57, [11, 65, 29, 66, 40], ⟨26, true, (116301/1000000)⟩⟩, ⟨.polynomial 7, [68, 66, 67, 6, 41], ⟨126, true, (83587/500000)⟩⟩, ⟨.polynomial 58, [15, 62, 12, 36, 48], ⟨358, true, (76359/500000)⟩⟩, ⟨.polynomial 59, [16, 58, 78, 27, 23], ⟨356, true, (47161/200000)⟩⟩, ⟨.polynomial 60, [79, 27, 16, 59, 24], ⟨369, true, (6381/31250)⟩⟩, ⟨.polynomial 61, [18, 59, 14, 2, 48], ⟨345, true, (164797/1000000)⟩⟩]
def state37 : List Endpoint := [⟨345, true, (164797/1000000)⟩, ⟨369, true, (6381/31250)⟩, ⟨356, true, (47161/200000)⟩, ⟨358, true, (76359/500000)⟩, ⟨126, true, (83587/500000)⟩, ⟨26, true, (116301/1000000)⟩, ⟨79, true, (60133/500000)⟩, ⟨15, true, (138087/1000000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 81, [15, 57, 7, 59, 42], ⟨59, true, (29407/250000)⟩⟩, ⟨.polynomial 11, [33, 58, 12, 60, 43], ⟨259, true, (36409/200000)⟩⟩, ⟨.polynomial 11, [34, 59, 13, 61, 39], ⟨145, true, (95583/500000)⟩⟩, ⟨.polynomial 12, [3, 60, 67, 62, 45], ⟨359, true, (31911/200000)⟩⟩, ⟨.polynomial 75, [40, 61, 63, 13, 46], ⟨569, true, (65269/500000)⟩⟩, ⟨.polynomial 14, [78, 61, 9, 63, 26], ⟨127, true, (34391/250000)⟩⟩, ⟨.polynomial 62, [87, 14, 19, 69, 33], ⟨16, true, (22401/125000)⟩⟩, ⟨.polynomial 77, [40, 45, 86, 82, 31], ⟨27, true, (10561/62500)⟩⟩]
def state38 : List Endpoint := [⟨27, true, (10561/62500)⟩, ⟨16, true, (22401/125000)⟩, ⟨127, true, (34391/250000)⟩, ⟨569, true, (65269/500000)⟩, ⟨359, true, (31911/200000)⟩, ⟨145, true, (95583/500000)⟩, ⟨259, true, (36409/200000)⟩, ⟨59, true, (29407/250000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 82, [41, 36, 87, 69, 32], ⟨67, true, (61557/500000)⟩⟩, ⟨.polynomial 64, [29, 91, 77, 28, 7, 42, 59], ⟨257, true, (166313/1000000)⟩⟩, ⟨.polynomial 20, [10, 87, 70, 91, 76, 24, 54], ⟨46, true, (79043/500000)⟩⟩, ⟨.polynomial 22, [7, 16, 10, 87, 29, 82, 62], ⟨269, true, (112963/1000000)⟩⟩, ⟨.polynomial 65, [9, 80, 69, 43, 71, 6, 37], ⟨149, true, (212221/1000000)⟩⟩, ⟨.polynomial 76, [37, 66, 32, 81, 92, 25, 46], ⟨259, false, (199329/500000)⟩⟩, ⟨.polynomial 25, [46, 77, 85, 81, 86, 78, 61], ⟨456, true, (232941/1000000)⟩⟩, ⟨.polynomial 68, [49, 35, 25, 94, 93, 45, 65], ⟨157, true, (134829/1000000)⟩⟩]
def state39 : List Endpoint := [⟨157, true, (134829/1000000)⟩, ⟨456, true, (232941/1000000)⟩, ⟨259, false, (199329/500000)⟩, ⟨149, true, (212221/1000000)⟩, ⟨269, true, (112963/1000000)⟩, ⟨46, true, (79043/500000)⟩, ⟨257, true, (166313/1000000)⟩, ⟨67, true, (61557/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 69, [83, 38, 3, 77, 81, 72, 59], ⟨467, true, (157863/1000000)⟩⟩, ⟨.polynomial 29, [22, 6, 89], ⟨24, true, (367387/1000000)⟩⟩, ⟨.polynomial 30, [10, 97, 8], ⟨25, true, (428289/1000000)⟩⟩, ⟨.polynomial 79, [70, 100, 21], ⟨56, false, (517647/1000000)⟩⟩, ⟨.polynomial 32, [101, 13, 83], ⟨13, true, (45651/125000)⟩⟩, ⟨.polynomial 70, [102, 12, 82], ⟨37, true, (154557/500000)⟩⟩, ⟨.polynomial 35, [101, 13, 50], ⟨56, true, (184691/500000)⟩⟩, ⟨.polynomial 37, [99, 94, 25], ⟨235, true, (84361/200000)⟩⟩]
def state40 : List Endpoint := [⟨235, true, (84361/200000)⟩, ⟨56, true, (184691/500000)⟩, ⟨37, true, (154557/500000)⟩, ⟨13, true, (45651/125000)⟩, ⟨56, false, (517647/1000000)⟩, ⟨25, true, (428289/1000000)⟩, ⟨24, true, (367387/1000000)⟩, ⟨467, true, (157863/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 39, [100, 12, 25], ⟨239, true, (82031/200000)⟩⟩, ⟨.polynomial 40, [97, 96, 10], ⟨245, true, (418941/1000000)⟩⟩, ⟨.polynomial 41, [98, 96, 9], ⟨247, true, (343863/1000000)⟩⟩, ⟨.polynomial 42, [99, 15, 50], ⟨249, true, (118009/250000)⟩⟩, ⟨.polynomial 71, [18, 22, 12], ⟨125, true, (219353/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [84, 101, 18, 34, 45, 103, 95], ⟨368, true, (124309/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,5, false⟩, [83, 98, 36, 22, 49, 6, 26], ⟨357, true, (65869/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,9, false⟩, [84, 99, 37, 23, 49, 6], ⟨379, true, (225987/1000000)⟩⟩]
def state41 : List Endpoint := [⟨379, true, (225987/1000000)⟩, ⟨357, true, (65869/200000)⟩, ⟨368, true, (124309/1000000)⟩, ⟨125, true, (219353/500000)⟩, ⟨249, true, (118009/250000)⟩, ⟨247, true, (343863/1000000)⟩, ⟨245, true, (418941/1000000)⟩, ⟨239, true, (82031/200000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨379, true, (225987/1000000)⟩, ⟨357, true, (65869/200000)⟩, ⟨368, true, (124309/1000000)⟩, ⟨125, true, (219353/500000)⟩, ⟨249, true, (118009/250000)⟩, ⟨247, true, (343863/1000000)⟩, ⟨245, true, (418941/1000000)⟩, ⟨235, true, (84361/200000)⟩, ⟨56, true, (184691/500000)⟩, ⟨37, true, (154557/500000)⟩, ⟨13, true, (45651/125000)⟩, ⟨56, false, (517647/1000000)⟩, ⟨25, true, (428289/1000000)⟩, ⟨24, true, (367387/1000000)⟩, ⟨467, true, (157863/1000000)⟩, ⟨157, true, (134829/1000000)⟩, ⟨259, false, (199329/500000)⟩, ⟨149, true, (212221/1000000)⟩, ⟨269, true, (112963/1000000)⟩, ⟨46, true, (79043/500000)⟩, ⟨257, true, (166313/1000000)⟩, ⟨67, true, (61557/500000)⟩, ⟨27, true, (10561/62500)⟩, ⟨127, true, (34391/250000)⟩, ⟨569, true, (65269/500000)⟩, ⟨359, true, (31911/200000)⟩, ⟨145, true, (95583/500000)⟩, ⟨259, true, (36409/200000)⟩, ⟨59, true, (29407/250000)⟩, ⟨345, true, (164797/1000000)⟩, ⟨356, true, (47161/200000)⟩, ⟨126, true, (83587/500000)⟩, ⟨79, true, (60133/500000)⟩, ⟨169, true, (85297/250000)⟩, ⟨45, true, (206589/500000)⟩, ⟨39, true, (355497/500000)⟩, ⟨35, true, (376559/500000)⟩, ⟨579, true, (25591/250000)⟩, ⟨149, false, (86885483/200000000)⟩, ⟨145, false, (4358427117/10000000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (183073843271/500000000000)⟩, ⟨124, false, (346010599/400000000)⟩, ⟨245, false, (125530983721/200000000000)⟩, ⟨123, false, (156304801323/250000000000)⟩, ⟨235, false, (360273/500000)⟩, ⟨58, false, (80789944879/100000000000)⟩, ⟨39, false, (111580355471/137500000000)⟩, ⟨35, false, (211613/250000)⟩, ⟨34, false, (197557254467/250000000000)⟩, ⟨29, false, (255435037931/500000000000)⟩, ⟨25, false, (320483564049/500000000000)⟩, ⟨24, false, (322727437747/500000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (145739663261/250000000000)⟩, ⟨349, true, (783213451697/2750000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (5641572883/10000000000)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 29, 30, 31, 32, 34, 36, 38, 40, 47, 50, 51, 52, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [50, 65, 32, 22, 34, 6, 56], ⟨457, true, (228017/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [51, 66, 33, 23, 9, 69, 25], ⟨567, true, (155729/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,9, true⟩, [50, 32, 10, 80, 49, 27], ⟨369, false, (175339/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [51, 4, 79, 12, 51], ⟨37, false, (424107/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [52, 5, 80, 13, 39, 32], ⟨79, true, (121073/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 2,5, true⟩, [53, 6, 81, 14, 56, 12], ⟨257, false, (290127/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,5, true⟩, [54, 7, 82, 15, 54], ⟨357, false, (222169/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,5, false⟩, [3, 65, 28, 85, 43, 8], ⟨356, true, (237367/1000000)⟩⟩]
def state42 : List Endpoint := [⟨356, true, (237367/1000000)⟩, ⟨357, false, (222169/500000)⟩, ⟨257, false, (290127/1000000)⟩, ⟨79, true, (121073/1000000)⟩, ⟨37, false, (424107/1000000)⟩, ⟨369, false, (175339/500000)⟩, ⟨567, true, (155729/1000000)⟩, ⟨457, true, (228017/1000000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 3,9, false⟩, [4, 66, 29, 86, 43, 8], ⟨369, true, (41093/200000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [5, 67, 30, 87, 43, 38, 8], ⟨456, true, (116563/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [21, 8, 31, 86, 85, 64, 43], ⟨179, true, (137589/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 7,9, true⟩, [56, 3, 79, 84, 76, 11, 48], ⟨679, true, (111373/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [56, 72, 43, 85, 16, 74, 29], ⟨469, true, (10811/40000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,2, false⟩, [56, 3, 81, 82, 26, 25], ⟨26, true, (23579/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [57, 4, 82, 83, 84, 17], ⟨126, true, (167833/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,1, true⟩, [58, 5, 83, 84, 57, 41], ⟨146, false, (580359/1000000)⟩⟩]
def state43 : List Endpoint := [⟨146, false, (580359/1000000)⟩, ⟨126, true, (167833/1000000)⟩, ⟨26, true, (23579/200000)⟩, ⟨469, true, (10811/40000)⟩, ⟨679, true, (111373/1000000)⟩, ⟨179, true, (137589/1000000)⟩, ⟨456, true, (116563/500000)⟩, ⟨369, true, (41093/200000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [58, 71, 39, 21, 43, 72, 70], ⟨579, true, (102573/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [1, 70, 31, 72, 87, 2], ⟨127, true, (17263/125000)⟩⟩, ⟨.polynomial 44, [76, 16], ⟨35, true, (755579/1000000)⟩⟩, ⟨.polynomial 45, [77, 7], ⟨39, true, (711223/1000000)⟩⟩, ⟨.polynomial 46, [6, 39, 89], ⟨24, true, (368981/1000000)⟩⟩, ⟨.polynomial 50, [99, 95, 23], ⟨38, true, (310309/1000000)⟩⟩, ⟨.polynomial 1, [99, 98, 21], ⟨45, true, (414017/1000000)⟩⟩, ⟨.polynomial 51, [99, 44, 21], ⟨56, true, (371843/1000000)⟩⟩]
def state44 : List Endpoint := [⟨56, true, (371843/1000000)⟩, ⟨45, true, (414017/1000000)⟩, ⟨38, true, (310309/1000000)⟩, ⟨24, true, (368981/1000000)⟩, ⟨39, true, (711223/1000000)⟩, ⟨35, true, (755579/1000000)⟩, ⟨127, true, (17263/125000)⟩, ⟨579, true, (102573/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 52, [45, 19, 12], ⟨69, true, (8889/25000)⟩⟩, ⟨.polynomial 72, [98, 43, 16], ⟨239, true, (102857/250000)⟩⟩, ⟨.polynomial 2, [95, 94, 16], ⟨245, true, (209563/500000)⟩⟩, ⟨.polynomial 54, [47, 9, 42], ⟨125, true, (219623/500000)⟩⟩, ⟨.polynomial 55, [87, 28, 17], ⟨139, true, (7134/15625)⟩⟩, ⟨.polynomial 73, [44, 27, 82], ⟨156, true, (191779/500000)⟩⟩, ⟨.polynomial 56, [83, 19, 18], ⟨169, true, (170981/500000)⟩⟩, ⟨.polynomial 80, [12, 106, 41, 59, 78], ⟨15, true, (139529/1000000)⟩⟩]
def state45 : List Endpoint := [⟨15, true, (139529/1000000)⟩, ⟨169, true, (170981/500000)⟩, ⟨156, true, (191779/500000)⟩, ⟨139, true, (7134/15625)⟩, ⟨125, true, (219623/500000)⟩, ⟨245, true, (209563/500000)⟩, ⟨239, true, (102857/250000)⟩, ⟨69, true, (8889/25000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨15, true, (139529/1000000)⟩, ⟨169, true, (170981/500000)⟩, ⟨156, true, (191779/500000)⟩, ⟨139, true, (7134/15625)⟩, ⟨125, true, (219623/500000)⟩, ⟨245, true, (209563/500000)⟩, ⟨239, true, (102857/250000)⟩, ⟨69, true, (8889/25000)⟩, ⟨56, true, (371843/1000000)⟩, ⟨45, true, (414017/1000000)⟩, ⟨38, true, (310309/1000000)⟩, ⟨24, true, (368981/1000000)⟩, ⟨39, true, (711223/1000000)⟩, ⟨35, true, (755579/1000000)⟩, ⟨579, true, (102573/1000000)⟩, ⟨146, false, (580359/1000000)⟩, ⟨469, true, (10811/40000)⟩, ⟨679, true, (111373/1000000)⟩, ⟨456, true, (116563/500000)⟩, ⟨357, false, (222169/500000)⟩, ⟨257, false, (290127/1000000)⟩, ⟨37, false, (424107/1000000)⟩, ⟨369, false, (175339/500000)⟩, ⟨567, true, (155729/1000000)⟩, ⟨379, true, (225987/1000000)⟩, ⟨357, true, (65869/200000)⟩, ⟨247, true, (343863/1000000)⟩, ⟨37, true, (154557/500000)⟩, ⟨13, true, (45651/125000)⟩, ⟨25, true, (428289/1000000)⟩, ⟨259, false, (199329/500000)⟩, ⟨257, true, (166313/1000000)⟩, ⟨59, true, (29407/250000)⟩, ⟨345, true, (164797/1000000)⟩, ⟨149, false, (86885483/200000000)⟩, ⟨145, false, (4358427117/10000000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (183073843271/500000000000)⟩, ⟨124, false, (346010599/400000000)⟩, ⟨245, false, (125530983721/200000000000)⟩, ⟨123, false, (156304801323/250000000000)⟩, ⟨235, false, (360273/500000)⟩, ⟨58, false, (80789944879/100000000000)⟩, ⟨39, false, (111580355471/137500000000)⟩, ⟨35, false, (211613/250000)⟩, ⟨34, false, (197557254467/250000000000)⟩, ⟨29, false, (255435037931/500000000000)⟩, ⟨25, false, (320483564049/500000000000)⟩, ⟨24, false, (322727437747/500000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (145739663261/250000000000)⟩, ⟨349, true, (783213451697/2750000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (5641572883/10000000000)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 19, 20, 22, 25, 26, 28, 29, 30, 32, 33, 37, 41, 42, 44, 48, 52, 60, 61, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.polynomial 6, [27, 32, 12, 72, 44], ⟨79, true, (60549/500000)⟩⟩, ⟨.polynomial 57, [12, 65, 30, 66, 40], ⟨26, true, (118131/1000000)⟩⟩, ⟨.polynomial 7, [68, 66, 67, 6, 41], ⟨126, true, (167913/1000000)⟩⟩, ⟨.polynomial 58, [16, 62, 13, 36, 48], ⟨358, true, (30727/200000)⟩⟩, ⟨.polynomial 59, [17, 58, 78, 29, 25], ⟨356, true, (118953/500000)⟩⟩, ⟨.polynomial 60, [79, 29, 17, 59, 26], ⟨369, true, (41103/200000)⟩⟩, ⟨.polynomial 61, [19, 59, 15, 2, 48], ⟨345, true, (165709/1000000)⟩⟩, ⟨.polynomial 81, [16, 57, 7, 59, 42], ⟨59, true, (23623/200000)⟩⟩]
def state46 : List Endpoint := [⟨59, true, (23623/200000)⟩, ⟨345, true, (165709/1000000)⟩, ⟨369, true, (41103/200000)⟩, ⟨356, true, (118953/500000)⟩, ⟨358, true, (30727/200000)⟩, ⟨126, true, (167913/1000000)⟩, ⟨26, true, (118131/1000000)⟩, ⟨79, true, (60549/500000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 11, [13, 58, 12, 60, 43], ⟨259, true, (183159/1000000)⟩⟩, ⟨.polynomial 11, [14, 59, 13, 61, 39], ⟨145, true, (200243/1000000)⟩⟩, ⟨.polynomial 12, [3, 60, 67, 62, 45], ⟨359, true, (639/4000)⟩⟩, ⟨.polynomial 75, [29, 61, 63, 13, 46], ⟨569, true, (131587/1000000)⟩⟩, ⟨.polynomial 14, [78, 61, 9, 63, 27], ⟨127, true, (138117/1000000)⟩⟩, ⟨.polynomial 62, [87, 14, 20, 69, 35], ⟨16, true, (184983/1000000)⟩⟩, ⟨.polynomial 77, [41, 45, 86, 82, 33], ⟨27, true, (87047/500000)⟩⟩, ⟨.polynomial 82, [42, 38, 87, 69, 34], ⟨67, true, (127801/1000000)⟩⟩]
def state47 : List Endpoint := [⟨67, true, (127801/1000000)⟩, ⟨27, true, (87047/500000)⟩, ⟨16, true, (184983/1000000)⟩, ⟨127, true, (138117/1000000)⟩, ⟨569, true, (131587/1000000)⟩, ⟨359, true, (639/4000)⟩, ⟨145, true, (200243/1000000)⟩, ⟨259, true, (183159/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 64, [30, 91, 77, 29, 7, 43, 59], ⟨257, true, (42029/250000)⟩⟩, ⟨.polynomial 20, [10, 87, 70, 91, 76, 25, 54], ⟨46, true, (160157/1000000)⟩⟩, ⟨.polynomial 22, [7, 16, 10, 87, 30, 82, 62], ⟨269, true, (56707/500000)⟩⟩, ⟨.polynomial 65, [9, 80, 69, 45, 71, 6, 39], ⟨149, true, (109343/500000)⟩⟩, ⟨.polynomial 76, [39, 66, 33, 81, 92, 26, 47], ⟨259, false, (383249/1000000)⟩⟩, ⟨.polynomial 68, [49, 35, 24, 93, 92, 46, 64], ⟨157, true, (136231/1000000)⟩⟩, ⟨.polynomial 69, [82, 39, 2, 76, 80, 71, 58], ⟨467, true, (79461/500000)⟩⟩, ⟨.polynomial 29, [21, 5, 88], ⟨24, true, (46411/125000)⟩⟩]
def state48 : List Endpoint := [⟨24, true, (46411/125000)⟩, ⟨467, true, (79461/500000)⟩, ⟨157, true, (136231/1000000)⟩, ⟨259, false, (383249/1000000)⟩, ⟨149, true, (109343/500000)⟩, ⟨269, true, (56707/500000)⟩, ⟨46, true, (160157/1000000)⟩, ⟨257, true, (42029/250000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 30, [9, 96, 7], ⟨25, true, (43521/100000)⟩⟩, ⟨.polynomial 79, [69, 99, 20], ⟨56, false, (257773/500000)⟩⟩, ⟨.polynomial 32, [100, 12, 82], ⟨13, true, (370983/1000000)⟩⟩, ⟨.polynomial 70, [101, 11, 81], ⟨37, true, (313801/1000000)⟩⟩, ⟨.polynomial 35, [100, 12, 51], ⟨56, true, (37653/100000)⟩⟩, ⟨.polynomial 37, [98, 93, 24], ⟨235, true, (211953/500000)⟩⟩, ⟨.polynomial 39, [99, 11, 24], ⟨239, true, (411929/1000000)⟩⟩, ⟨.polynomial 41, [96, 94, 8], ⟨247, true, (172461/500000)⟩⟩]
def state49 : List Endpoint := [⟨247, true, (172461/500000)⟩, ⟨239, true, (411929/1000000)⟩, ⟨235, true, (211953/500000)⟩, ⟨56, true, (37653/100000)⟩, ⟨37, true, (313801/1000000)⟩, ⟨13, true, (370983/1000000)⟩, ⟨56, false, (257773/500000)⟩, ⟨25, true, (43521/100000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 42, [97, 13, 48], ⟨249, true, (476689/1000000)⟩⟩, ⟨.polynomial 71, [16, 20, 11], ⟨125, true, (13827/31250)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [82, 99, 16, 32, 44, 101, 93], ⟨368, true, (12431/100000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,5, false⟩, [81, 96, 34, 20, 48, 5, 24], ⟨357, true, (20677/62500)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,9, false⟩, [82, 97, 35, 21, 48, 5], ⟨379, true, (227117/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [83, 98, 36, 22, 46, 42, 89], ⟨457, true, (28593/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [84, 99, 37, 23, 9, 102, 26], ⟨567, true, (39441/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,5, true⟩, [83, 34, 10, 113, 83], ⟨356, false, (188461/500000)⟩⟩]
def state50 : List Endpoint := [⟨356, false, (188461/500000)⟩, ⟨567, true, (39441/250000)⟩, ⟨457, true, (28593/125000)⟩, ⟨379, true, (227117/1000000)⟩, ⟨357, true, (20677/62500)⟩, ⟨368, true, (12431/100000)⟩, ⟨125, true, (13827/31250)⟩, ⟨249, true, (476689/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨356, false, (188461/500000)⟩, ⟨567, true, (39441/250000)⟩, ⟨457, true, (28593/125000)⟩, ⟨379, true, (227117/1000000)⟩, ⟨357, true, (20677/62500)⟩, ⟨368, true, (12431/100000)⟩, ⟨125, true, (13827/31250)⟩, ⟨249, true, (476689/1000000)⟩, ⟨247, true, (172461/500000)⟩, ⟨235, true, (211953/500000)⟩, ⟨56, true, (37653/100000)⟩, ⟨37, true, (313801/1000000)⟩, ⟨13, true, (370983/1000000)⟩, ⟨56, false, (257773/500000)⟩, ⟨25, true, (43521/100000)⟩, ⟨24, true, (46411/125000)⟩, ⟨467, true, (79461/500000)⟩, ⟨157, true, (136231/1000000)⟩, ⟨259, false, (383249/1000000)⟩, ⟨149, true, (109343/500000)⟩, ⟨269, true, (56707/500000)⟩, ⟨46, true, (160157/1000000)⟩, ⟨257, true, (42029/250000)⟩, ⟨67, true, (127801/1000000)⟩, ⟨127, true, (138117/1000000)⟩, ⟨359, true, (639/4000)⟩, ⟨145, true, (200243/1000000)⟩, ⟨259, true, (183159/1000000)⟩, ⟨59, true, (23623/200000)⟩, ⟨345, true, (165709/1000000)⟩, ⟨356, true, (118953/500000)⟩, ⟨126, true, (167913/1000000)⟩, ⟨169, true, (170981/500000)⟩, ⟨45, true, (414017/1000000)⟩, ⟨39, true, (711223/1000000)⟩, ⟨35, true, (755579/1000000)⟩, ⟨579, true, (102573/1000000)⟩, ⟨149, false, (86885483/200000000)⟩, ⟨145, false, (4358427117/10000000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (183073843271/500000000000)⟩, ⟨124, false, (346010599/400000000)⟩, ⟨245, false, (125530983721/200000000000)⟩, ⟨123, false, (156304801323/250000000000)⟩, ⟨235, false, (360273/500000)⟩, ⟨58, false, (80789944879/100000000000)⟩, ⟨39, false, (111580355471/137500000000)⟩, ⟨35, false, (211613/250000)⟩, ⟨34, false, (197557254467/250000000000)⟩, ⟨29, false, (255435037931/500000000000)⟩, ⟨25, false, (320483564049/500000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (145739663261/250000000000)⟩, ⟨349, true, (783213451697/2750000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (5641572883/10000000000)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 27, 29, 30, 31, 32, 33, 35, 37, 41, 49, 52, 53, 54, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111, 112, 113, 114, 115] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 3,9, true⟩, [47, 30, 10, 75, 46, 25], ⟨369, false, (85951/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [48, 5, 74, 12, 48], ⟨37, false, (21131/50000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [49, 6, 75, 13, 36, 30], ⟨79, true, (12193/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 2,5, true⟩, [50, 7, 76, 14, 53, 12], ⟨257, false, (286347/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,5, true⟩, [51, 8, 77, 15, 51], ⟨357, false, (439651/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,5, false⟩, [3, 61, 28, 80, 40, 9], ⟨356, true, (239071/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,9, false⟩, [4, 62, 29, 81, 40, 9], ⟨369, true, (206487/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [5, 63, 30, 82, 40, 36, 9], ⟨456, true, (234221/1000000)⟩⟩]
def state51 : List Endpoint := [⟨456, true, (234221/1000000)⟩, ⟨369, true, (206487/1000000)⟩, ⟨356, true, (239071/1000000)⟩, ⟨357, false, (439651/1000000)⟩, ⟨257, false, (286347/1000000)⟩, ⟨79, true, (12193/100000)⟩, ⟨37, false, (21131/50000)⟩, ⟨369, false, (85951/250000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [21, 9, 31, 81, 80, 60, 40], ⟨179, true, (13791/100000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 7,9, true⟩, [53, 3, 75, 79, 72, 12, 45], ⟨679, true, (22309/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [53, 68, 41, 80, 17, 70, 29], ⟨469, true, (13741/50000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,2, false⟩, [53, 3, 77, 78, 26, 25], ⟨26, true, (119499/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [54, 4, 78, 79, 80, 18], ⟨126, true, (16839/100000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,1, true⟩, [55, 5, 79, 80, 54, 39], ⟨146, false, (289507/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [55, 67, 38, 22, 41, 68, 66], ⟨579, true, (102693/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [1, 66, 31, 68, 83, 2], ⟨127, true, (27703/200000)⟩⟩]
def state52 : List Endpoint := [⟨127, true, (27703/200000)⟩, ⟨579, true, (102693/1000000)⟩, ⟨146, false, (289507/500000)⟩, ⟨126, true, (16839/100000)⟩, ⟨26, true, (119499/1000000)⟩, ⟨469, true, (13741/50000)⟩, ⟨679, true, (22309/200000)⟩, ⟨179, true, (13791/100000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 44, [72, 17], ⟨35, true, (378807/500000)⟩⟩, ⟨.polynomial 45, [73, 7], ⟨39, true, (142279/200000)⟩⟩, ⟨.polynomial 46, [6, 39, 85], ⟨24, true, (23291/62500)⟩⟩, ⟨.polynomial 50, [94, 90, 24], ⟨38, true, (31031/100000)⟩⟩, ⟨.polynomial 1, [94, 93, 22], ⟨45, true, (51843/125000)⟩⟩, ⟨.polynomial 51, [94, 44, 22], ⟨56, true, (75713/200000)⟩⟩, ⟨.polynomial 52, [45, 19, 12], ⟨69, true, (90319/250000)⟩⟩, ⟨.polynomial 72, [93, 43, 16], ⟨239, true, (412901/1000000)⟩⟩]
def state53 : List Endpoint := [⟨239, true, (412901/1000000)⟩, ⟨69, true, (90319/250000)⟩, ⟨56, true, (75713/200000)⟩, ⟨45, true, (51843/125000)⟩, ⟨38, true, (31031/100000)⟩, ⟨24, true, (23291/62500)⟩, ⟨39, true, (142279/200000)⟩, ⟨35, true, (378807/500000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 2, [91, 90, 16], ⟨245, true, (420221/1000000)⟩⟩, ⟨.polynomial 54, [47, 9, 42], ⟨125, true, (221431/500000)⟩⟩, ⟨.polynomial 55, [83, 29, 17], ⟨139, true, (458027/1000000)⟩⟩, ⟨.polynomial 73, [44, 28, 78], ⟨156, true, (77399/200000)⟩⟩, ⟨.polynomial 56, [79, 19, 18], ⟨169, true, (68491/200000)⟩⟩, ⟨.polynomial 80, [12, 101, 41, 57, 75], ⟨15, true, (70411/500000)⟩⟩, ⟨.polynomial 6, [41, 58, 12, 103, 77], ⟨79, true, (121949/1000000)⟩⟩, ⟨.polynomial 57, [12, 97, 45, 98, 73], ⟨26, true, (119701/1000000)⟩⟩]
def state54 : List Endpoint := [⟨26, true, (119701/1000000)⟩, ⟨79, true, (121949/1000000)⟩, ⟨15, true, (70411/500000)⟩, ⟨169, true, (68491/200000)⟩, ⟨156, true, (77399/200000)⟩, ⟨139, true, (458027/1000000)⟩, ⟨125, true, (221431/500000)⟩, ⟨245, true, (420221/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨26, true, (119701/1000000)⟩, ⟨79, true, (121949/1000000)⟩, ⟨15, true, (70411/500000)⟩, ⟨169, true, (68491/200000)⟩, ⟨156, true, (77399/200000)⟩, ⟨139, true, (458027/1000000)⟩, ⟨125, true, (221431/500000)⟩, ⟨245, true, (420221/1000000)⟩, ⟨239, true, (412901/1000000)⟩, ⟨69, true, (90319/250000)⟩, ⟨56, true, (75713/200000)⟩, ⟨45, true, (51843/125000)⟩, ⟨38, true, (31031/100000)⟩, ⟨39, true, (142279/200000)⟩, ⟨35, true, (378807/500000)⟩, ⟨579, true, (102693/1000000)⟩, ⟨146, false, (289507/500000)⟩, ⟨469, true, (13741/50000)⟩, ⟨679, true, (22309/200000)⟩, ⟨456, true, (234221/1000000)⟩, ⟨357, false, (439651/1000000)⟩, ⟨257, false, (286347/1000000)⟩, ⟨37, false, (21131/50000)⟩, ⟨369, false, (85951/250000)⟩, ⟨356, false, (188461/500000)⟩, ⟨567, true, (39441/250000)⟩, ⟨379, true, (227117/1000000)⟩, ⟨357, true, (20677/62500)⟩, ⟨247, true, (172461/500000)⟩, ⟨37, true, (313801/1000000)⟩, ⟨13, true, (370983/1000000)⟩, ⟨259, false, (383249/1000000)⟩, ⟨257, true, (42029/250000)⟩, ⟨345, true, (165709/1000000)⟩, ⟨149, false, (86885483/200000000)⟩, ⟨145, false, (4358427117/10000000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (183073843271/500000000000)⟩, ⟨124, false, (346010599/400000000)⟩, ⟨245, false, (125530983721/200000000000)⟩, ⟨123, false, (156304801323/250000000000)⟩, ⟨235, false, (360273/500000)⟩, ⟨58, false, (80789944879/100000000000)⟩, ⟨39, false, (111580355471/137500000000)⟩, ⟨35, false, (211613/250000)⟩, ⟨34, false, (197557254467/250000000000)⟩, ⟨29, false, (255435037931/500000000000)⟩, ⟨25, false, (320483564049/500000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (145739663261/250000000000)⟩, ⟨349, true, (783213451697/2750000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (5641572883/10000000000)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 17, 18, 21, 22, 24, 27, 28, 30, 31, 32, 33, 35, 36, 40, 43, 44, 50, 54, 61, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.polynomial 7, [65, 63, 64, 6, 39], ⟨126, true, (168449/1000000)⟩⟩, ⟨.polynomial 58, [15, 59, 13, 34, 46], ⟨358, true, (19279/125000)⟩⟩, ⟨.polynomial 59, [16, 55, 74, 29, 24], ⟨356, true, (119759/500000)⟩⟩, ⟨.polynomial 60, [75, 29, 16, 56, 25], ⟨369, true, (8261/40000)⟩⟩, ⟨.polynomial 61, [18, 56, 15, 2, 46], ⟨345, true, (41597/250000)⟩⟩, ⟨.polynomial 81, [16, 54, 7, 56, 40], ⟨59, true, (59273/500000)⟩⟩, ⟨.polynomial 11, [13, 55, 12, 57, 41], ⟨259, true, (46041/250000)⟩⟩, ⟨.polynomial 11, [14, 56, 13, 58, 38], ⟨145, true, (209437/1000000)⟩⟩]
def state55 : List Endpoint := [⟨145, true, (209437/1000000)⟩, ⟨259, true, (46041/250000)⟩, ⟨59, true, (59273/500000)⟩, ⟨345, true, (41597/250000)⟩, ⟨369, true, (8261/40000)⟩, ⟨356, true, (119759/500000)⟩, ⟨358, true, (19279/125000)⟩, ⟨126, true, (168449/1000000)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 12, [3, 57, 64, 59, 43], ⟨359, true, (31979/200000)⟩⟩, ⟨.polynomial 75, [28, 58, 60, 13, 44], ⟨569, true, (66277/500000)⟩⟩, ⟨.polynomial 14, [75, 58, 9, 60, 26], ⟨127, true, (34631/250000)⟩⟩, ⟨.polynomial 83, [83, 36, 21, 64, 35], ⟨67, true, (132331/1000000)⟩⟩, ⟨.polynomial 62, [84, 15, 21, 67, 35], ⟨16, true, (190361/1000000)⟩⟩, ⟨.polynomial 77, [42, 45, 83, 79, 33], ⟨27, true, (17901/100000)⟩⟩, ⟨.polynomial 64, [29, 87, 74, 28, 7, 43, 57], ⟨257, true, (169809/1000000)⟩⟩, ⟨.polynomial 20, [10, 83, 67, 87, 73, 25, 52], ⟨46, true, (162037/1000000)⟩⟩]
def state56 : List Endpoint := [⟨46, true, (162037/1000000)⟩, ⟨257, true, (169809/1000000)⟩, ⟨27, true, (17901/100000)⟩, ⟨16, true, (190361/1000000)⟩, ⟨67, true, (132331/1000000)⟩, ⟨127, true, (34631/250000)⟩, ⟨569, true, (66277/500000)⟩, ⟨359, true, (31979/200000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 22, [7, 16, 10, 83, 29, 79, 60], ⟨269, true, (113797/1000000)⟩⟩, ⟨.polynomial 65, [9, 77, 66, 45, 68, 6, 38], ⟨149, true, (45007/200000)⟩⟩, ⟨.polynomial 76, [38, 64, 32, 78, 88, 26, 47], ⟨259, false, (184427/500000)⟩⟩, ⟨.polynomial 68, [49, 34, 24, 89, 88, 46, 62], ⟨157, true, (137353/1000000)⟩⟩, ⟨.polynomial 69, [79, 38, 2, 73, 77, 68, 56], ⟨467, true, (79959/500000)⟩⟩, ⟨.polynomial 29, [21, 5, 85], ⟨24, true, (187369/500000)⟩⟩, ⟨.polynomial 30, [8, 92, 7], ⟨25, true, (441819/1000000)⟩⟩, ⟨.polynomial 79, [67, 95, 20], ⟨56, false, (256967/500000)⟩⟩]
def state57 : List Endpoint := [⟨56, false, (256967/500000)⟩, ⟨25, true, (441819/1000000)⟩, ⟨24, true, (187369/500000)⟩, ⟨467, true, (79959/500000)⟩, ⟨157, true, (137353/1000000)⟩, ⟨259, false, (184427/500000)⟩, ⟨149, true, (45007/200000)⟩, ⟨269, true, (113797/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 32, [96, 11, 79], ⟨13, true, (376361/1000000)⟩⟩, ⟨.polynomial 70, [97, 13, 78], ⟨37, true, (318331/1000000)⟩⟩, ⟨.polynomial 35, [96, 14, 51], ⟨56, true, (76619/200000)⟩⟩, ⟨.polynomial 37, [94, 90, 24], ⟨235, true, (212759/500000)⟩⟩, ⟨.polynomial 39, [95, 11, 24], ⟨239, true, (206661/500000)⟩⟩, ⟨.polynomial 41, [93, 91, 8], ⟨247, true, (172959/500000)⟩⟩, ⟨.polynomial 42, [94, 13, 47], ⟨249, true, (481617/1000000)⟩⟩, ⟨.polynomial 71, [16, 20, 11], ⟨125, true, (222843/500000)⟩⟩]
def state58 : List Endpoint := [⟨125, true, (222843/500000)⟩, ⟨249, true, (481617/1000000)⟩, ⟨247, true, (172959/500000)⟩, ⟨239, true, (206661/500000)⟩, ⟨235, true, (212759/500000)⟩, ⟨56, true, (76619/200000)⟩, ⟨37, true, (318331/1000000)⟩, ⟨13, true, (376361/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 3,5, false⟩, [78, 92, 33, 18, 46, 4, 23], ⟨357, true, (332111/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,9, false⟩, [79, 93, 34, 19, 46, 4], ⟨379, true, (228167/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [80, 94, 35, 20, 45, 41, 85], ⟨457, true, (229681/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [81, 95, 36, 21, 8, 98, 25], ⟨567, true, (159669/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,5, true⟩, [80, 33, 9, 108, 80], ⟨356, false, (370357/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,9, true⟩, [81, 34, 10, 109, 80, 28], ⟨369, false, (168747/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [82, 5, 108, 12, 82], ⟨37, false, (421341/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [83, 6, 109, 13, 52, 33], ⟨79, true, (122743/1000000)⟩⟩]
def state59 : List Endpoint := [⟨79, true, (122743/1000000)⟩, ⟨37, false, (421341/1000000)⟩, ⟨369, false, (168747/500000)⟩, ⟨356, false, (370357/1000000)⟩, ⟨567, true, (159669/1000000)⟩, ⟨457, true, (229681/1000000)⟩, ⟨379, true, (228167/1000000)⟩, ⟨357, true, (332111/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨79, true, (122743/1000000)⟩, ⟨37, false, (421341/1000000)⟩, ⟨369, false, (168747/500000)⟩, ⟨356, false, (370357/1000000)⟩, ⟨567, true, (159669/1000000)⟩, ⟨457, true, (229681/1000000)⟩, ⟨379, true, (228167/1000000)⟩, ⟨357, true, (332111/1000000)⟩, ⟨125, true, (222843/500000)⟩, ⟨249, true, (481617/1000000)⟩, ⟨247, true, (172959/500000)⟩, ⟨235, true, (212759/500000)⟩, ⟨37, true, (318331/1000000)⟩, ⟨13, true, (376361/1000000)⟩, ⟨56, false, (256967/500000)⟩, ⟨25, true, (441819/1000000)⟩, ⟨24, true, (187369/500000)⟩, ⟨467, true, (79959/500000)⟩, ⟨157, true, (137353/1000000)⟩, ⟨259, false, (184427/500000)⟩, ⟨149, true, (45007/200000)⟩, ⟨269, true, (113797/1000000)⟩, ⟨46, true, (162037/1000000)⟩, ⟨257, true, (169809/1000000)⟩, ⟨67, true, (132331/1000000)⟩, ⟨127, true, (34631/250000)⟩, ⟨145, true, (209437/1000000)⟩, ⟨259, true, (46041/250000)⟩, ⟨59, true, (59273/500000)⟩, ⟨345, true, (41597/250000)⟩, ⟨126, true, (168449/1000000)⟩, ⟨169, true, (68491/200000)⟩, ⟨45, true, (51843/125000)⟩, ⟨38, true, (31031/100000)⟩, ⟨39, true, (142279/200000)⟩, ⟨35, true, (378807/500000)⟩, ⟨579, true, (102693/1000000)⟩, ⟨149, false, (86885483/200000000)⟩, ⟨145, false, (4358427117/10000000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (183073843271/500000000000)⟩, ⟨124, false, (346010599/400000000)⟩, ⟨245, false, (125530983721/200000000000)⟩, ⟨123, false, (156304801323/250000000000)⟩, ⟨235, false, (360273/500000)⟩, ⟨58, false, (80789944879/100000000000)⟩, ⟨39, false, (111580355471/137500000000)⟩, ⟨35, false, (211613/250000)⟩, ⟨34, false, (197557254467/250000000000)⟩, ⟨29, false, (255435037931/500000000000)⟩, ⟨25, false, (320483564049/500000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (145739663261/250000000000)⟩, ⟨349, true, (783213451697/2750000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (5641572883/10000000000)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 28, 29, 32, 33, 34, 35, 39, 43, 51, 52, 53, 54, 55, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 2,5, true⟩, [47, 7, 73, 12, 50, 11], ⟨257, false, (14137/50000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,5, true⟩, [48, 8, 74, 13, 48], ⟨357, false, (435121/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,5, false⟩, [3, 58, 26, 77, 37, 9], ⟨356, true, (15033/62500)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,9, false⟩, [4, 59, 27, 78, 37, 9], ⟨369, true, (207383/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [5, 60, 28, 79, 36, 33, 9], ⟨456, true, (29397/125000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [19, 9, 29, 78, 77, 57, 36], ⟨179, true, (6907/50000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 7,9, true⟩, [50, 3, 72, 76, 69, 12, 42], ⟨679, true, (6981/62500)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [50, 65, 37, 77, 16, 67, 27], ⟨469, true, (34913/125000)⟩⟩]
def state60 : List Endpoint := [⟨469, true, (34913/125000)⟩, ⟨679, true, (6981/62500)⟩, ⟨179, true, (6907/50000)⟩, ⟨456, true, (29397/125000)⟩, ⟨369, true, (207383/1000000)⟩, ⟨356, true, (15033/62500)⟩, ⟨357, false, (435121/1000000)⟩, ⟨257, false, (14137/50000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 0,2, false⟩, [50, 3, 74, 75, 24, 23], ⟨26, true, (120989/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [51, 4, 75, 76, 77, 17], ⟨126, true, (168867/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,1, true⟩, [52, 5, 76, 77, 51, 36], ⟨146, false, (144413/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [52, 64, 36, 21, 38, 65, 63], ⟨579, true, (102801/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [1, 63, 29, 65, 80, 2], ⟨127, true, (69459/500000)⟩⟩, ⟨.polynomial 44, [69, 17], ⟨35, true, (759519/1000000)⟩⟩, ⟨.polynomial 45, [70, 7], ⟨39, true, (355773/500000)⟩⟩, ⟨.polynomial 46, [6, 37, 82], ⟨24, true, (188013/500000)⟩⟩]
def state61 : List Endpoint := [⟨24, true, (188013/500000)⟩, ⟨39, true, (355773/500000)⟩, ⟨35, true, (759519/1000000)⟩, ⟨127, true, (69459/500000)⟩, ⟨579, true, (102801/1000000)⟩, ⟨146, false, (144413/250000)⟩, ⟨126, true, (168867/1000000)⟩, ⟨26, true, (120989/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 1, [90, 89, 21], ⟨45, true, (415681/1000000)⟩⟩, ⟨.polynomial 51, [90, 41, 21], ⟨56, true, (77/200)⟩⟩, ⟨.polynomial 52, [42, 18, 11], ⟨69, true, (36677/100000)⟩⟩, ⟨.polynomial 72, [89, 40, 15], ⟨239, true, (20709/50000)⟩⟩, ⟨.polynomial 2, [87, 86, 15], ⟨245, true, (52647/125000)⟩⟩, ⟨.polynomial 54, [44, 8, 39], ⟨125, true, (1394/3125)⟩⟩, ⟨.polynomial 55, [79, 28, 16], ⟨139, true, (459307/1000000)⟩⟩, ⟨.polynomial 73, [41, 27, 74], ⟨156, true, (195011/500000)⟩⟩]
def state62 : List Endpoint := [⟨156, true, (195011/500000)⟩, ⟨139, true, (459307/1000000)⟩, ⟨125, true, (1394/3125)⟩, ⟨245, true, (52647/125000)⟩, ⟨239, true, (20709/50000)⟩, ⟨69, true, (36677/100000)⟩, ⟨56, true, (77/200)⟩, ⟨45, true, (415681/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 56, [75, 18, 17], ⟨169, true, (85709/250000)⟩⟩, ⟨.polynomial 80, [11, 97, 38, 53, 71], ⟨15, true, (142023/1000000)⟩⟩, ⟨.polynomial 57, [10, 92, 41, 93, 68], ⟨26, true, (6059/50000)⟩⟩, ⟨.polynomial 7, [95, 93, 94, 5, 69], ⟨126, true, (84463/500000)⟩⟩, ⟨.polynomial 58, [14, 89, 61, 57, 76], ⟨358, true, (154723/1000000)⟩⟩, ⟨.polynomial 59, [15, 85, 104, 36, 30], ⟨356, true, (60237/250000)⟩⟩, ⟨.polynomial 60, [105, 36, 15, 86, 31], ⟨369, true, (207417/1000000)⟩⟩, ⟨.polynomial 61, [17, 86, 14, 2, 76], ⟨345, true, (83519/500000)⟩⟩]
def state63 : List Endpoint := [⟨345, true, (83519/500000)⟩, ⟨369, true, (207417/1000000)⟩, ⟨356, true, (60237/250000)⟩, ⟨358, true, (154723/1000000)⟩, ⟨126, true, (84463/500000)⟩, ⟨26, true, (6059/50000)⟩, ⟨15, true, (142023/1000000)⟩, ⟨169, true, (85709/250000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def kept64 : List Endpoint := [⟨345, true, (83519/500000)⟩, ⟨369, true, (207417/1000000)⟩, ⟨356, true, (60237/250000)⟩, ⟨126, true, (84463/500000)⟩, ⟨26, true, (6059/50000)⟩, ⟨15, true, (142023/1000000)⟩, ⟨169, true, (85709/250000)⟩, ⟨156, true, (195011/500000)⟩, ⟨139, true, (459307/1000000)⟩, ⟨125, true, (1394/3125)⟩, ⟨245, true, (52647/125000)⟩, ⟨239, true, (20709/50000)⟩, ⟨69, true, (36677/100000)⟩, ⟨56, true, (77/200)⟩, ⟨45, true, (415681/1000000)⟩, ⟨39, true, (355773/500000)⟩, ⟨35, true, (759519/1000000)⟩, ⟨579, true, (102801/1000000)⟩, ⟨146, false, (144413/250000)⟩, ⟨469, true, (34913/125000)⟩, ⟨679, true, (6981/62500)⟩, ⟨456, true, (29397/125000)⟩, ⟨357, false, (435121/1000000)⟩, ⟨257, false, (14137/50000)⟩, ⟨369, false, (168747/500000)⟩, ⟨356, false, (370357/1000000)⟩, ⟨567, true, (159669/1000000)⟩, ⟨379, true, (228167/1000000)⟩, ⟨357, true, (332111/1000000)⟩, ⟨247, true, (172959/500000)⟩, ⟨37, true, (318331/1000000)⟩, ⟨13, true, (376361/1000000)⟩, ⟨259, false, (184427/500000)⟩, ⟨257, true, (169809/1000000)⟩, ⟨38, true, (31031/100000)⟩, ⟨149, false, (86885483/200000000)⟩, ⟨145, false, (4358427117/10000000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (183073843271/500000000000)⟩, ⟨124, false, (346010599/400000000)⟩, ⟨245, false, (125530983721/200000000000)⟩, ⟨123, false, (156304801323/250000000000)⟩, ⟨235, false, (360273/500000)⟩, ⟨58, false, (80789944879/100000000000)⟩, ⟨39, false, (111580355471/137500000000)⟩, ⟨35, false, (211613/250000)⟩, ⟨34, false, (197557254467/250000000000)⟩, ⟨29, false, (255435037931/500000000000)⟩, ⟨25, false, (320483564049/500000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (145739663261/250000000000)⟩, ⟨349, true, (783213451697/2750000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (5641572883/10000000000)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked64 : references state63 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 20, 21, 24, 25, 27, 30, 31, 34, 35, 36, 38, 39, 42, 44, 45, 51, 55, 65, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept64 := by decide +kernel

def steps64 : List Step := [⟨.polynomial 81, [14, 50, 5, 52, 36], ⟨59, true, (59501/500000)⟩⟩, ⟨.polynomial 11, [11, 51, 10, 53, 37], ⟨259, true, (92527/500000)⟩⟩, ⟨.polynomial 11, [12, 52, 11, 54, 34], ⟨145, true, (218663/1000000)⟩⟩, ⟨.polynomial 12, [3, 53, 60, 55, 39], ⟨359, true, (80017/500000)⟩⟩, ⟨.polynomial 75, [25, 54, 56, 11, 40], ⟨569, true, (33351/250000)⟩⟩, ⟨.polynomial 14, [71, 54, 8, 56, 23], ⟨127, true, (8683/62500)⟩⟩, ⟨.polynomial 83, [79, 32, 19, 60, 31], ⟨67, true, (136771/1000000)⟩⟩, ⟨.polynomial 62, [80, 13, 19, 63, 31], ⟨16, true, (195539/1000000)⟩⟩]
def state64 : List Endpoint := [⟨16, true, (195539/1000000)⟩, ⟨67, true, (136771/1000000)⟩, ⟨127, true, (8683/62500)⟩, ⟨569, true, (33351/250000)⟩, ⟨359, true, (80017/500000)⟩, ⟨145, true, (218663/1000000)⟩, ⟨259, true, (92527/500000)⟩, ⟨59, true, (59501/500000)⟩] ++ kept64
theorem checked64 : replayWithCorners facts clauses kept64 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 77, [38, 41, 79, 75, 30], ⟨27, true, (91931/500000)⟩⟩, ⟨.polynomial 84, [39, 26, 80, 36, 31], ⟨79, true, (4959/40000)⟩⟩, ⟨.polynomial 64, [27, 84, 71, 26, 8, 40, 54], ⟨257, true, (171417/1000000)⟩⟩, ⟨.polynomial 20, [11, 80, 64, 84, 70, 24, 49], ⟨46, true, (40959/250000)⟩⟩, ⟨.polynomial 22, [8, 16, 11, 80, 27, 76, 57], ⟨269, true, (114163/1000000)⟩⟩, ⟨.polynomial 65, [10, 74, 63, 42, 65, 7, 36], ⟨149, true, (231401/1000000)⟩⟩, ⟨.polynomial 76, [36, 61, 30, 75, 85, 25, 44], ⟨259, false, (71081/200000)⟩⟩, ⟨.polynomial 68, [46, 32, 23, 86, 85, 43, 59], ⟨157, true, (138377/1000000)⟩⟩]
def state65 : List Endpoint := [⟨157, true, (138377/1000000)⟩, ⟨259, false, (71081/200000)⟩, ⟨149, true, (231401/1000000)⟩, ⟨269, true, (114163/1000000)⟩, ⟨46, true, (40959/250000)⟩, ⟨257, true, (171417/1000000)⟩, ⟨79, true, (4959/40000)⟩, ⟨27, true, (91931/500000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 69, [76, 36, 2, 70, 74, 65, 53], ⟨467, true, (1609/10000)⟩⟩, ⟨.polynomial 29, [21, 5, 82], ⟨24, true, (11813/31250)⟩⟩, ⟨.polynomial 30, [9, 89, 7], ⟨25, true, (448279/1000000)⟩⟩, ⟨.polynomial 79, [64, 92, 21], ⟨56, false, (64063/125000)⟩⟩, ⟨.polynomial 32, [93, 12, 76], ⟨13, true, (381539/1000000)⟩⟩, ⟨.polynomial 70, [94, 14, 75], ⟨37, true, (322771/1000000)⟩⟩, ⟨.polynomial 35, [93, 15, 48], ⟨56, true, (1217/3125)⟩⟩, ⟨.polynomial 37, [91, 87, 25], ⟨235, true, (106737/250000)⟩⟩]
def state66 : List Endpoint := [⟨235, true, (106737/250000)⟩, ⟨56, true, (1217/3125)⟩, ⟨37, true, (322771/1000000)⟩, ⟨13, true, (381539/1000000)⟩, ⟨56, false, (64063/125000)⟩, ⟨25, true, (448279/1000000)⟩, ⟨24, true, (11813/31250)⟩, ⟨467, true, (1609/10000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 39, [92, 11, 25], ⟨239, true, (20729/50000)⟩⟩, ⟨.polynomial 41, [90, 88, 8], ⟨247, true, (3469/10000)⟩⟩, ⟨.polynomial 42, [91, 13, 45], ⟨249, true, (486467/1000000)⟩⟩, ⟨.polynomial 71, [16, 21, 11], ⟨125, true, (224361/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,5, false⟩, [75, 89, 18, 19, 44, 4, 24], ⟨357, true, (166969/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,9, false⟩, [76, 90, 19, 20, 44, 4], ⟨379, true, (230139/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [77, 91, 20, 21, 44, 40, 82], ⟨457, true, (231381/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [78, 92, 21, 22, 8, 95, 26], ⟨567, true, (80753/500000)⟩⟩]
def state67 : List Endpoint := [⟨567, true, (80753/500000)⟩, ⟨457, true, (231381/1000000)⟩, ⟨379, true, (230139/1000000)⟩, ⟨357, true, (166969/500000)⟩, ⟨125, true, (224361/500000)⟩, ⟨249, true, (486467/1000000)⟩, ⟨247, true, (3469/10000)⟩, ⟨239, true, (20729/50000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 3,5, true⟩, [77, 34, 9, 105, 77], ⟨356, false, (91003/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,9, true⟩, [78, 35, 10, 106, 77, 29], ⟨369, false, (82849/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [79, 5, 105, 12, 79], ⟨37, false, (209757/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 2,5, true⟩, [80, 6, 106, 13, 83, 11], ⟨257, false, (13961/50000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,5, true⟩, [81, 7, 107, 14, 81], ⟨357, false, (430681/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,5, false⟩, [2, 91, 30, 110, 53, 8], ⟨356, true, (242403/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,9, false⟩, [3, 92, 31, 111, 53, 8], ⟨369, true, (208757/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [4, 93, 32, 112, 53, 39, 8], ⟨456, true, (118211/500000)⟩⟩]
def state68 : List Endpoint := [⟨456, true, (118211/500000)⟩, ⟨369, true, (208757/1000000)⟩, ⟨356, true, (242403/1000000)⟩, ⟨357, false, (430681/1000000)⟩, ⟨257, false, (13961/50000)⟩, ⟨37, false, (209757/500000)⟩, ⟨369, false, (82849/250000)⟩, ⟨356, false, (91003/250000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def kept69 : List Endpoint := [⟨456, true, (118211/500000)⟩, ⟨369, true, (208757/1000000)⟩, ⟨356, true, (242403/1000000)⟩, ⟨357, false, (430681/1000000)⟩, ⟨257, false, (13961/50000)⟩, ⟨37, false, (209757/500000)⟩, ⟨369, false, (82849/250000)⟩, ⟨356, false, (91003/250000)⟩, ⟨567, true, (80753/500000)⟩, ⟨457, true, (231381/1000000)⟩, ⟨379, true, (230139/1000000)⟩, ⟨357, true, (166969/500000)⟩, ⟨125, true, (224361/500000)⟩, ⟨249, true, (486467/1000000)⟩, ⟨247, true, (3469/10000)⟩, ⟨37, true, (322771/1000000)⟩, ⟨13, true, (381539/1000000)⟩, ⟨56, false, (64063/125000)⟩, ⟨25, true, (448279/1000000)⟩, ⟨24, true, (11813/31250)⟩, ⟨467, true, (1609/10000)⟩, ⟨157, true, (138377/1000000)⟩, ⟨259, false, (71081/200000)⟩, ⟨149, true, (231401/1000000)⟩, ⟨269, true, (114163/1000000)⟩, ⟨46, true, (40959/250000)⟩, ⟨257, true, (171417/1000000)⟩, ⟨79, true, (4959/40000)⟩, ⟨67, true, (136771/1000000)⟩, ⟨127, true, (8683/62500)⟩, ⟨145, true, (218663/1000000)⟩, ⟨259, true, (92527/500000)⟩, ⟨59, true, (59501/500000)⟩, ⟨345, true, (83519/500000)⟩, ⟨126, true, (84463/500000)⟩, ⟨169, true, (85709/250000)⟩, ⟨579, true, (102801/1000000)⟩, ⟨38, true, (31031/100000)⟩, ⟨149, false, (86885483/200000000)⟩, ⟨145, false, (4358427117/10000000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (183073843271/500000000000)⟩, ⟨124, false, (346010599/400000000)⟩, ⟨245, false, (125530983721/200000000000)⟩, ⟨123, false, (156304801323/250000000000)⟩, ⟨235, false, (360273/500000)⟩, ⟨58, false, (80789944879/100000000000)⟩, ⟨39, false, (111580355471/137500000000)⟩, ⟨35, false, (211613/250000)⟩, ⟨34, false, (197557254467/250000000000)⟩, ⟨29, false, (255435037931/500000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (145739663261/250000000000)⟩, ⟨349, true, (783213451697/2750000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (5641572883/10000000000)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked69 : references state68 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 33, 34, 37, 38, 39, 40, 43, 46, 57, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept69 := by decide +kernel

def steps69 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [17, 8, 28, 73, 72, 52, 35], ⟨179, true, (27667/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 7,9, true⟩, [46, 3, 67, 71, 64, 11, 37], ⟨679, true, (22393/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [46, 60, 36, 72, 15, 62, 25], ⟨469, true, (28377/100000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,2, false⟩, [46, 3, 69, 70, 22, 21], ⟨26, true, (1913/15625)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [47, 4, 70, 71, 72, 16], ⟨126, true, (169317/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,1, true⟩, [48, 5, 71, 72, 47, 35], ⟨146, false, (115257/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [48, 59, 35, 20, 37, 60, 58], ⟨579, true, (6431/62500)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [1, 58, 27, 60, 75, 2], ⟨127, true, (3483/25000)⟩⟩]
def state69 : List Endpoint := [⟨127, true, (3483/25000)⟩, ⟨579, true, (6431/62500)⟩, ⟨146, false, (115257/200000)⟩, ⟨126, true, (169317/1000000)⟩, ⟨26, true, (1913/15625)⟩, ⟨469, true, (28377/100000)⟩, ⟨679, true, (22393/200000)⟩, ⟨179, true, (27667/200000)⟩] ++ kept69
theorem checked69 : replayWithCorners facts clauses kept69 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 44, [64, 16], ⟨35, true, (190339/250000)⟩⟩, ⟨.polynomial 45, [65, 7], ⟨39, true, (142363/200000)⟩⟩, ⟨.polynomial 46, [6, 35, 77], ⟨24, true, (94817/250000)⟩⟩, ⟨.polynomial 1, [85, 84, 20], ⟨45, true, (417381/1000000)⟩⟩, ⟨.polynomial 51, [85, 40, 20], ⟨56, true, (391277/1000000)⟩⟩, ⟨.polynomial 52, [41, 40, 11], ⟨69, true, (372711/1000000)⟩⟩, ⟨.polynomial 72, [84, 38, 15], ⟨239, true, (5199/12500)⟩⟩, ⟨.polynomial 2, [82, 81, 15], ⟨245, true, (211211/500000)⟩⟩]
def state70 : List Endpoint := [⟨245, true, (211211/500000)⟩, ⟨239, true, (5199/12500)⟩, ⟨69, true, (372711/1000000)⟩, ⟨56, true, (391277/1000000)⟩, ⟨45, true, (417381/1000000)⟩, ⟨24, true, (94817/250000)⟩, ⟨39, true, (142363/200000)⟩, ⟨35, true, (190339/250000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 54, [42, 8, 37], ⟨125, true, (224557/500000)⟩⟩, ⟨.polynomial 55, [74, 27, 16], ⟨139, true, (230737/500000)⟩⟩, ⟨.polynomial 73, [39, 26, 69], ⟨156, true, (392883/1000000)⟩⟩, ⟨.polynomial 56, [70, 18, 17], ⟨169, true, (3433/10000)⟩⟩, ⟨.polynomial 80, [11, 92, 36, 52, 67], ⟨15, true, (28641/200000)⟩⟩, ⟨.polynomial 57, [10, 87, 39, 88, 64], ⟨26, true, (61309/500000)⟩⟩, ⟨.polynomial 7, [90, 88, 89, 5, 65], ⟨126, true, (271/1600)⟩⟩, ⟨.polynomial 58, [14, 84, 60, 56, 72], ⟨358, true, (31039/200000)⟩⟩]
def state71 : List Endpoint := [⟨358, true, (31039/200000)⟩, ⟨126, true, (271/1600)⟩, ⟨26, true, (61309/500000)⟩, ⟨15, true, (28641/200000)⟩, ⟨169, true, (3433/10000)⟩, ⟨156, true, (392883/1000000)⟩, ⟨139, true, (230737/500000)⟩, ⟨125, true, (224557/500000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 59, [15, 80, 99, 35, 29], ⟨356, true, (24281/100000)⟩⟩, ⟨.polynomial 60, [100, 35, 15, 81, 30], ⟨369, true, (208817/1000000)⟩⟩, ⟨.polynomial 61, [17, 81, 14, 2, 72], ⟨345, true, (167819/1000000)⟩⟩, ⟨.polynomial 81, [15, 79, 6, 81, 66], ⟨59, true, (119617/1000000)⟩⟩, ⟨.polynomial 11, [12, 80, 11, 82, 67], ⟨259, true, (11623/62500)⟩⟩, ⟨.polynomial 11, [13, 81, 12, 83, 51], ⟨145, true, (228057/1000000)⟩⟩, ⟨.polynomial 12, [3, 82, 89, 84, 69], ⟨359, true, (801/5000)⟩⟩, ⟨.polynomial 75, [31, 83, 85, 12, 70], ⟨569, true, (3357/25000)⟩⟩]
def state72 : List Endpoint := [⟨569, true, (3357/25000)⟩, ⟨359, true, (801/5000)⟩, ⟨145, true, (228057/1000000)⟩, ⟨259, true, (11623/62500)⟩, ⟨59, true, (119617/1000000)⟩, ⟨345, true, (167819/1000000)⟩, ⟨369, true, (208817/1000000)⟩, ⟨356, true, (24281/100000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def kept73 : List Endpoint := [⟨569, true, (3357/25000)⟩, ⟨359, true, (801/5000)⟩, ⟨145, true, (228057/1000000)⟩, ⟨259, true, (11623/62500)⟩, ⟨59, true, (119617/1000000)⟩, ⟨345, true, (167819/1000000)⟩, ⟨369, true, (208817/1000000)⟩, ⟨356, true, (24281/100000)⟩, ⟨126, true, (271/1600)⟩, ⟨26, true, (61309/500000)⟩, ⟨169, true, (3433/10000)⟩, ⟨139, true, (230737/500000)⟩, ⟨245, true, (211211/500000)⟩, ⟨239, true, (5199/12500)⟩, ⟨69, true, (372711/1000000)⟩, ⟨56, true, (391277/1000000)⟩, ⟨45, true, (417381/1000000)⟩, ⟨39, true, (142363/200000)⟩, ⟨35, true, (190339/250000)⟩, ⟨579, true, (6431/62500)⟩, ⟨146, false, (115257/200000)⟩, ⟨469, true, (28377/100000)⟩, ⟨679, true, (22393/200000)⟩, ⟨357, false, (430681/1000000)⟩, ⟨257, false, (13961/50000)⟩, ⟨369, false, (82849/250000)⟩, ⟨356, false, (91003/250000)⟩, ⟨567, true, (80753/500000)⟩, ⟨379, true, (230139/1000000)⟩, ⟨357, true, (166969/500000)⟩, ⟨247, true, (3469/10000)⟩, ⟨37, true, (322771/1000000)⟩, ⟨13, true, (381539/1000000)⟩, ⟨257, true, (171417/1000000)⟩, ⟨38, true, (31031/100000)⟩, ⟨149, false, (86885483/200000000)⟩, ⟨145, false, (4358427117/10000000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (183073843271/500000000000)⟩, ⟨124, false, (346010599/400000000)⟩, ⟨245, false, (125530983721/200000000000)⟩, ⟨123, false, (156304801323/250000000000)⟩, ⟨235, false, (360273/500000)⟩, ⟨58, false, (80789944879/100000000000)⟩, ⟨39, false, (111580355471/137500000000)⟩, ⟨35, false, (211613/250000)⟩, ⟨34, false, (197557254467/250000000000)⟩, ⟨29, false, (255435037931/500000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (783213451697/2750000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (5641572883/10000000000)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked73 : references state72 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 14, 16, 17, 18, 19, 20, 22, 23, 25, 26, 29, 30, 35, 36, 38, 39, 40, 42, 43, 46, 47, 48, 58, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept73 := by decide +kernel

def steps73 : List Step := [⟨.polynomial 14, [64, 48, 8, 50, 20], ⟨127, true, (13933/100000)⟩⟩, ⟨.polynomial 83, [72, 28, 16, 54, 27], ⟨67, true, (35307/250000)⟩⟩, ⟨.polynomial 62, [73, 12, 16, 57, 27], ⟨16, true, (100467/500000)⟩⟩, ⟨.polynomial 77, [34, 36, 72, 68, 26], ⟨27, true, (188713/1000000)⟩⟩, ⟨.polynomial 84, [35, 23, 73, 32, 27], ⟨79, true, (12681/100000)⟩⟩, ⟨.polynomial 64, [24, 77, 64, 23, 8, 36, 49], ⟨257, true, (86507/500000)⟩⟩, ⟨.polynomial 20, [11, 73, 58, 77, 63, 21, 44], ⟨46, true, (165629/1000000)⟩⟩, ⟨.polynomial 22, [8, 16, 11, 73, 24, 69, 52], ⟨269, true, (28639/250000)⟩⟩]
def state73 : List Endpoint := [⟨269, true, (28639/250000)⟩, ⟨46, true, (165629/1000000)⟩, ⟨257, true, (86507/500000)⟩, ⟨79, true, (12681/100000)⟩, ⟨27, true, (188713/1000000)⟩, ⟨16, true, (100467/500000)⟩, ⟨67, true, (35307/250000)⟩, ⟨127, true, (13933/100000)⟩] ++ kept73
theorem checked73 : replayWithCorners facts clauses kept73 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 65, [10, 67, 57, 38, 59, 7, 32], ⟨149, true, (59477/250000)⟩⟩, ⟨.polynomial 76, [32, 56, 27, 68, 78, 22, 40], ⟨259, false, (171229/500000)⟩⟩, ⟨.polynomial 68, [42, 29, 21, 79, 78, 39, 54], ⟨157, true, (27907/200000)⟩⟩, ⟨.polynomial 69, [69, 33, 2, 64, 67, 59, 48], ⟨467, true, (161997/1000000)⟩⟩, ⟨.polynomial 29, [21, 5, 75], ⟨24, true, (381247/1000000)⟩⟩, ⟨.polynomial 30, [9, 82, 7], ⟨25, true, (454727/1000000)⟩⟩, ⟨.polynomial 32, [85, 11, 69], ⟨13, true, (193467/500000)⟩⟩, ⟨.polynomial 70, [86, 13, 68], ⟨37, true, (81807/250000)⟩⟩]
def state74 : List Endpoint := [⟨37, true, (81807/250000)⟩, ⟨13, true, (193467/500000)⟩, ⟨25, true, (454727/1000000)⟩, ⟨24, true, (381247/1000000)⟩, ⟨467, true, (161997/1000000)⟩, ⟨157, true, (27907/200000)⟩, ⟨259, false, (171229/500000)⟩, ⟨149, true, (59477/250000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 35, [85, 14, 43], ⟨56, true, (197867/500000)⟩⟩, ⟨.polynomial 37, [83, 79, 24], ⟨235, true, (42881/100000)⟩⟩, ⟨.polynomial 39, [84, 10, 24], ⟨239, true, (416373/1000000)⟩⟩, ⟨.polynomial 41, [82, 80, 7], ⟨247, true, (347997/1000000)⟩⟩, ⟨.polynomial 42, [83, 12, 41], ⟨249, true, (245663/500000)⟩⟩, ⟨.polynomial 71, [15, 20, 10], ⟨125, true, (451879/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,5, false⟩, [69, 81, 17, 18, 40, 4, 23], ⟨357, true, (336311/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,9, false⟩, [70, 82, 18, 19, 40, 4], ⟨379, true, (116467/500000)⟩⟩]
def state75 : List Endpoint := [⟨379, true, (116467/500000)⟩, ⟨357, true, (336311/1000000)⟩, ⟨125, true, (451879/1000000)⟩, ⟨249, true, (245663/500000)⟩, ⟨247, true, (347997/1000000)⟩, ⟨239, true, (416373/1000000)⟩, ⟨235, true, (42881/100000)⟩, ⟨56, true, (197867/500000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [71, 83, 19, 20, 40, 36, 75], ⟨457, true, (233821/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [72, 84, 20, 21, 8, 87, 25], ⟨567, true, (163359/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,5, true⟩, [71, 33, 9, 97, 71], ⟨356, false, (178859/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,9, true⟩, [72, 34, 10, 98, 71, 28], ⟨369, false, (325343/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [73, 5, 97, 12, 73], ⟨37, false, (417141/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,5, false⟩, [74, 6, 98, 13, 74], ⟨57, false, (182913/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,5, true⟩, [75, 7, 99, 14, 75], ⟨357, false, (26639/62500)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 0,5, false⟩, [2, 84, 29, 102, 76, 1], ⟨56, false, (254903/500000)⟩⟩]
def state76 : List Endpoint := [⟨56, false, (254903/500000)⟩, ⟨357, false, (26639/62500)⟩, ⟨57, false, (182913/1000000)⟩, ⟨37, false, (417141/1000000)⟩, ⟨369, false, (325343/1000000)⟩, ⟨356, false, (178859/500000)⟩, ⟨567, true, (163359/1000000)⟩, ⟨457, true, (233821/1000000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def kept77 : List Endpoint := [⟨56, false, (254903/500000)⟩, ⟨357, false, (26639/62500)⟩, ⟨37, false, (417141/1000000)⟩, ⟨369, false, (325343/1000000)⟩, ⟨356, false, (178859/500000)⟩, ⟨567, true, (163359/1000000)⟩, ⟨457, true, (233821/1000000)⟩, ⟨379, true, (116467/500000)⟩, ⟨357, true, (336311/1000000)⟩, ⟨125, true, (451879/1000000)⟩, ⟨249, true, (245663/500000)⟩, ⟨247, true, (347997/1000000)⟩, ⟨37, true, (81807/250000)⟩, ⟨13, true, (193467/500000)⟩, ⟨25, true, (454727/1000000)⟩, ⟨24, true, (381247/1000000)⟩, ⟨467, true, (161997/1000000)⟩, ⟨157, true, (27907/200000)⟩, ⟨259, false, (171229/500000)⟩, ⟨149, true, (59477/250000)⟩, ⟨269, true, (28639/250000)⟩, ⟨46, true, (165629/1000000)⟩, ⟨257, true, (86507/500000)⟩, ⟨79, true, (12681/100000)⟩, ⟨67, true, (35307/250000)⟩, ⟨127, true, (13933/100000)⟩, ⟨145, true, (228057/1000000)⟩, ⟨259, true, (11623/62500)⟩, ⟨59, true, (119617/1000000)⟩, ⟨345, true, (167819/1000000)⟩, ⟨126, true, (271/1600)⟩, ⟨169, true, (3433/10000)⟩, ⟨45, true, (417381/1000000)⟩, ⟨39, true, (142363/200000)⟩, ⟨35, true, (190339/250000)⟩, ⟨579, true, (6431/62500)⟩, ⟨38, true, (31031/100000)⟩, ⟨149, false, (86885483/200000000)⟩, ⟨145, false, (4358427117/10000000000)⟩, ⟨358, false, (183073843271/500000000000)⟩, ⟨124, false, (346010599/400000000)⟩, ⟨245, false, (125530983721/200000000000)⟩, ⟨123, false, (156304801323/250000000000)⟩, ⟨235, false, (360273/500000)⟩, ⟨58, false, (80789944879/100000000000)⟩, ⟨39, false, (111580355471/137500000000)⟩, ⟨35, false, (211613/250000)⟩, ⟨34, false, (197557254467/250000000000)⟩, ⟨29, false, (255435037931/500000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (783213451697/2750000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked77 : references state76 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 30, 31, 34, 35, 36, 37, 40, 42, 48, 49, 50, 51, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept77 := by decide +kernel

def steps77 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 3,5, false⟩, [2, 54, 24, 71, 34, 8], ⟨356, true, (3059/12500)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,9, false⟩, [3, 55, 25, 72, 34, 8], ⟨369, true, (52657/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [4, 56, 26, 73, 34, 31, 8], ⟨456, true, (59543/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [3, 8, 27, 72, 71, 53, 34], ⟨179, true, (6933/50000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 7,9, true⟩, [47, 3, 66, 70, 63, 11, 39], ⟨679, true, (56169/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [47, 61, 35, 71, 15, 62, 24], ⟨469, true, (288307/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,2, false⟩, [47, 3, 68, 69, 21, 20], ⟨26, true, (61933/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [48, 4, 69, 70, 71, 16], ⟨126, true, (33957/200000)⟩⟩]
def state77 : List Endpoint := [⟨126, true, (33957/200000)⟩, ⟨26, true, (61933/500000)⟩, ⟨469, true, (288307/1000000)⟩, ⟨679, true, (56169/500000)⟩, ⟨179, true, (6933/50000)⟩, ⟨456, true, (59543/250000)⟩, ⟨369, true, (52657/250000)⟩, ⟨356, true, (3059/12500)⟩] ++ kept77
theorem checked77 : replayWithCorners facts clauses kept77 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 4,1, true⟩, [49, 5, 70, 71, 48, 34], ⟨146, false, (574893/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [49, 60, 34, 20, 36, 61, 59], ⟨579, true, (20599/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [1, 59, 26, 61, 74, 2], ⟨127, true, (139733/1000000)⟩⟩, ⟨.polynomial 44, [65, 16], ⟨35, true, (763209/1000000)⟩⟩, ⟨.polynomial 45, [66, 7], ⟨39, true, (178047/250000)⟩⟩, ⟨.polynomial 46, [6, 34, 76], ⟨24, true, (76499/200000)⟩⟩, ⟨.polynomial 85, [60, 85, 13], ⟨56, false, (127183/250000)⟩⟩, ⟨.polynomial 1, [85, 84, 21], ⟨45, true, (419821/1000000)⟩⟩]
def state78 : List Endpoint := [⟨45, true, (419821/1000000)⟩, ⟨56, false, (127183/250000)⟩, ⟨24, true, (76499/200000)⟩, ⟨39, true, (178047/250000)⟩, ⟨35, true, (763209/1000000)⟩, ⟨127, true, (139733/1000000)⟩, ⟨579, true, (20599/200000)⟩, ⟨146, false, (574893/1000000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 51, [85, 40, 21], ⟨56, true, (397587/1000000)⟩⟩, ⟨.polynomial 52, [41, 40, 12], ⟨69, true, (47547/125000)⟩⟩, ⟨.polynomial 72, [84, 38, 16], ⟨239, true, (52273/125000)⟩⟩, ⟨.polynomial 2, [82, 81, 16], ⟨245, true, (106043/250000)⟩⟩, ⟨.polynomial 54, [42, 9, 37], ⟨125, true, (226141/500000)⟩⟩, ⟨.polynomial 55, [76, 28, 17], ⟨139, true, (232297/500000)⟩⟩, ⟨.polynomial 56, [71, 18, 17], ⟨169, true, (171999/500000)⟩⟩, ⟨.polynomial 80, [11, 91, 36, 51, 68], ⟨15, true, (144501/1000000)⟩⟩]
def state79 : List Endpoint := [⟨15, true, (144501/1000000)⟩, ⟨169, true, (171999/500000)⟩, ⟨139, true, (232297/500000)⟩, ⟨125, true, (226141/500000)⟩, ⟨245, true, (106043/250000)⟩, ⟨239, true, (52273/125000)⟩, ⟨69, true, (47547/125000)⟩, ⟨56, true, (397587/1000000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def kept80 : List Endpoint := [⟨15, true, (144501/1000000)⟩, ⟨169, true, (171999/500000)⟩, ⟨139, true, (232297/500000)⟩, ⟨125, true, (226141/500000)⟩, ⟨245, true, (106043/250000)⟩, ⟨239, true, (52273/125000)⟩, ⟨69, true, (47547/125000)⟩, ⟨56, true, (397587/1000000)⟩, ⟨45, true, (419821/1000000)⟩, ⟨56, false, (127183/250000)⟩, ⟨24, true, (76499/200000)⟩, ⟨39, true, (178047/250000)⟩, ⟨35, true, (763209/1000000)⟩, ⟨579, true, (20599/200000)⟩, ⟨469, true, (288307/1000000)⟩, ⟨679, true, (56169/500000)⟩, ⟨179, true, (6933/50000)⟩, ⟨357, false, (26639/62500)⟩, ⟨37, false, (417141/1000000)⟩, ⟨369, false, (325343/1000000)⟩, ⟨356, false, (178859/500000)⟩, ⟨567, true, (163359/1000000)⟩, ⟨379, true, (116467/500000)⟩, ⟨357, true, (336311/1000000)⟩, ⟨37, true, (81807/250000)⟩, ⟨13, true, (193467/500000)⟩, ⟨25, true, (454727/1000000)⟩, ⟨259, false, (171229/500000)⟩, ⟨257, true, (86507/500000)⟩, ⟨345, true, (167819/1000000)⟩, ⟨38, true, (31031/100000)⟩, ⟨149, false, (86885483/200000000)⟩, ⟨145, false, (4358427117/10000000000)⟩, ⟨358, false, (183073843271/500000000000)⟩, ⟨245, false, (125530983721/200000000000)⟩, ⟨235, false, (360273/500000)⟩, ⟨58, false, (80789944879/100000000000)⟩, ⟨39, false, (111580355471/137500000000)⟩, ⟨35, false, (211613/250000)⟩, ⟨34, false, (197557254467/250000000000)⟩, ⟨29, false, (255435037931/500000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (783213451697/2750000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked80 : references state79 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 18, 19, 20, 25, 26, 27, 28, 29, 31, 32, 36, 37, 38, 42, 46, 53, 60, 61, 62, 63, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96] = some kept80 := by decide +kernel

def steps80 : List Step := [⟨.polynomial 57, [10, 53, 26, 54, 34], ⟨26, true, (124051/1000000)⟩⟩, ⟨.polynomial 7, [56, 54, 55, 4, 35], ⟨126, true, (33969/200000)⟩⟩, ⟨.polynomial 58, [14, 51, 32, 31, 41], ⟨358, true, (155719/1000000)⟩⟩, ⟨.polynomial 59, [15, 49, 64, 26, 21], ⟨356, true, (245133/1000000)⟩⟩, ⟨.polynomial 60, [65, 26, 15, 50, 22], ⟨369, true, (210711/1000000)⟩⟩, ⟨.polynomial 61, [17, 50, 13, 2, 41], ⟨345, true, (84387/500000)⟩⟩, ⟨.polynomial 81, [14, 48, 6, 50, 38], ⟨59, true, (60207/500000)⟩⟩, ⟨.polynomial 11, [11, 49, 10, 51, 39], ⟨259, true, (187017/1000000)⟩⟩]
def state80 : List Endpoint := [⟨259, true, (187017/1000000)⟩, ⟨59, true, (60207/500000)⟩, ⟨345, true, (84387/500000)⟩, ⟨369, true, (210711/1000000)⟩, ⟨356, true, (245133/1000000)⟩, ⟨358, true, (155719/1000000)⟩, ⟨126, true, (33969/200000)⟩, ⟨26, true, (124051/1000000)⟩] ++ kept80
theorem checked80 : replayWithCorners facts clauses kept80 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 11, [12, 50, 11, 52, 35], ⟨145, true, (47603/200000)⟩⟩, ⟨.polynomial 83, [70, 30, 16, 55, 29], ⟨67, true, (29167/200000)⟩⟩, ⟨.polynomial 62, [71, 11, 16, 57, 29], ⟨16, true, (207063/1000000)⟩⟩, ⟨.polynomial 77, [35, 39, 71, 67, 28], ⟨27, true, (38741/200000)⟩⟩, ⟨.polynomial 84, [36, 25, 72, 34, 29], ⟨79, true, (64949/500000)⟩⟩, ⟨.polynomial 86, [61, 55, 15, 57, 44], ⟨359, true, (160427/1000000)⟩⟩, ⟨.polynomial 63, [58, 15, 28, 56, 45], ⟨569, true, (423/3125)⟩⟩, ⟨.polynomial 64, [28, 77, 65, 27, 7, 39, 52], ⟨257, true, (174683/1000000)⟩⟩]
def state81 : List Endpoint := [⟨257, true, (174683/1000000)⟩, ⟨569, true, (423/3125)⟩, ⟨359, true, (160427/1000000)⟩, ⟨79, true, (64949/500000)⟩, ⟨27, true, (38741/200000)⟩, ⟨16, true, (207063/1000000)⟩, ⟨67, true, (29167/200000)⟩, ⟨145, true, (47603/200000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 87, [14, 76, 57, 42, 68, 16, 25], ⟨127, true, (8787/62500)⟩⟩, ⟨.polynomial 20, [11, 75, 62, 78, 66, 24, 50], ⟨46, true, (83737/500000)⟩⟩, ⟨.polynomial 22, [4, 17, 11, 75, 29, 71, 56], ⟨269, true, (114989/1000000)⟩⟩, ⟨.polynomial 76, [36, 59, 31, 69, 79, 24, 43], ⟨259, false, (65933/200000)⟩⟩, ⟨.polynomial 88, [36, 81, 7, 67, 79, 66, 39], ⟨17, true, (12919/125000)⟩⟩, ⟨.polynomial 68, [46, 34, 23, 81, 80, 44, 58], ⟨157, true, (4403/31250)⟩⟩, ⟨.polynomial 29, [21, 4, 76], ⟨24, true, (15381/40000)⟩⟩, ⟨.polynomial 30, [11, 83, 7], ⟨25, true, (115347/250000)⟩⟩]
def state82 : List Endpoint := [⟨25, true, (115347/250000)⟩, ⟨24, true, (15381/40000)⟩, ⟨157, true, (4403/31250)⟩, ⟨17, true, (12919/125000)⟩, ⟨259, false, (65933/200000)⟩, ⟨269, true, (114989/1000000)⟩, ⟨46, true, (83737/500000)⟩, ⟨127, true, (8787/62500)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def kept83 : List Endpoint := [⟨25, true, (115347/250000)⟩, ⟨24, true, (15381/40000)⟩, ⟨157, true, (4403/31250)⟩, ⟨17, true, (12919/125000)⟩, ⟨259, false, (65933/200000)⟩, ⟨269, true, (114989/1000000)⟩, ⟨127, true, (8787/62500)⟩, ⟨257, true, (174683/1000000)⟩, ⟨569, true, (423/3125)⟩, ⟨359, true, (160427/1000000)⟩, ⟨79, true, (64949/500000)⟩, ⟨27, true, (38741/200000)⟩, ⟨16, true, (207063/1000000)⟩, ⟨67, true, (29167/200000)⟩, ⟨145, true, (47603/200000)⟩, ⟨259, true, (187017/1000000)⟩, ⟨345, true, (84387/500000)⟩, ⟨369, true, (210711/1000000)⟩, ⟨356, true, (245133/1000000)⟩, ⟨126, true, (33969/200000)⟩, ⟨26, true, (124051/1000000)⟩, ⟨169, true, (171999/500000)⟩, ⟨245, true, (106043/250000)⟩, ⟨45, true, (419821/1000000)⟩, ⟨39, true, (178047/250000)⟩, ⟨35, true, (763209/1000000)⟩, ⟨579, true, (20599/200000)⟩, ⟨679, true, (56169/500000)⟩, ⟨179, true, (6933/50000)⟩, ⟨567, true, (163359/1000000)⟩, ⟨38, true, (31031/100000)⟩, ⟨245, false, (125530983721/200000000000)⟩, ⟨235, false, (360273/500000)⟩, ⟨35, false, (211613/250000)⟩, ⟨29, false, (255435037931/500000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked83 : references state82 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 22, 23, 25, 28, 32, 35, 36, 37, 39, 40, 45, 54, 58, 59, 62, 64, 66, 67, 68, 70, 71, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86] = some kept83 := by decide +kernel

def steps83 : List Step := [⟨.polynomial 89, [20, 48, 42], ⟨28, true, (310051/1000000)⟩⟩, ⟨.polynomial 31, [12, 11, 42], ⟨29, true, (416603/1000000)⟩⟩, ⟨.polynomial 32, [53, 14, 41], ⟨13, true, (393063/1000000)⟩⟩, ⟨.polynomial 70, [54, 16, 41], ⟨37, true, (66367/200000)⟩⟩, ⟨.polynomial 35, [54, 17, 33], ⟨56, true, (201097/500000)⟩⟩, ⟨.polynomial 36, [18, 15, 32], ⟨69, true, (388071/1000000)⟩⟩, ⟨.polynomial 37, [53, 49, 24], ⟨235, true, (431133/1000000)⟩⟩, ⟨.polynomial 38, [54, 26, 46], ⟨123, true, (71169/200000)⟩⟩]
def state83 : List Endpoint := [⟨123, true, (71169/200000)⟩, ⟨235, true, (431133/1000000)⟩, ⟨69, true, (388071/1000000)⟩, ⟨56, true, (201097/500000)⟩, ⟨37, true, (66367/200000)⟩, ⟨13, true, (393063/1000000)⟩, ⟨29, true, (416603/1000000)⟩, ⟨28, true, (310051/1000000)⟩] ++ kept83
theorem checked83 : replayWithCorners facts clauses kept83 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 39, [55, 13, 25], ⟨239, true, (4187/10000)⟩⟩, ⟨.polynomial 71, [16, 15, 11], ⟨125, true, (456171/1000000)⟩⟩, ⟨.polynomial 90, [16, 51, 38], ⟨129, true, (93063/250000)⟩⟩, ⟨.polynomial 91, [25], ⟨134, false, (152397/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,5, false⟩, [46, 53, 22, 23, 37, 5, 21], ⟨357, true, (33899/100000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,9, false⟩, [47, 54, 23, 24, 37, 4], ⟨379, true, (23611/100000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [48, 55, 24, 25, 37, 36, 51], ⟨457, true, (236701/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [49, 56, 25, 26, 10, 58, 23], ⟨567, true, (165347/1000000)⟩⟩]
def state84 : List Endpoint := [⟨567, true, (165347/1000000)⟩, ⟨457, true, (236701/1000000)⟩, ⟨379, true, (23611/100000)⟩, ⟨357, true, (33899/100000)⟩, ⟨134, false, (152397/200000)⟩, ⟨129, true, (93063/250000)⟩, ⟨125, true, (456171/1000000)⟩, ⟨239, true, (4187/10000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 3,5, true⟩, [49, 34, 11, 67, 49], ⟨356, false, (175629/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [50, 4, 67, 13, 50], ⟨37, false, (207231/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,5, false⟩, [51, 5, 68, 14, 51], ⟨57, false, (175627/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,5, true⟩, [52, 6, 69, 15, 52], ⟨357, false, (421617/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 0,5, false⟩, [2, 58, 33, 71, 53, 1], ⟨56, false, (101199/200000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,5, false⟩, [3, 59, 34, 72, 46, 8], ⟨356, true, (247319/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [4, 60, 35, 73, 45, 38, 7], ⟨456, true, (240347/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,7, true⟩, [5, 61, 36, 74, 73, 3], ⟨567, false, (211539/1000000)⟩⟩]
def state85 : List Endpoint := [⟨567, false, (211539/1000000)⟩, ⟨456, true, (240347/1000000)⟩, ⟨356, true, (247319/1000000)⟩, ⟨56, false, (101199/200000)⟩, ⟨357, false, (421617/1000000)⟩, ⟨57, false, (175627/1000000)⟩, ⟨37, false, (207231/500000)⟩, ⟨356, false, (175629/500000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [3, 8, 37, 74, 73, 59, 45], ⟨179, true, (34783/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 7,9, true⟩, [57, 3, 68, 72, 66, 11, 51], ⟨679, true, (112761/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,2, false⟩, [57, 3, 69, 70, 27, 26], ⟨26, true, (125339/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [58, 4, 70, 71, 72, 17], ⟨126, true, (170421/1000000)⟩⟩]
def state86 : List Endpoint := [⟨126, true, (170421/1000000)⟩, ⟨26, true, (125339/1000000)⟩, ⟨679, true, (112761/1000000)⟩, ⟨179, true, (34783/250000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10]), ((-310051/1000000),[])]
def factor1 : Polynomial := [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12]), ((-416603/1000000),[])]
def factor2 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-31031/100000),[])]
def factor3 : Polynomial := [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12]), ((-178047/250000),[])]
def factor4 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-393063/1000000),[])]
def factor5 : Polynomial := [(1,[2]), (-1,[1]), ((-431133/1000000),[])]
def factor6 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-71169/200000),[])]
def factor7 : Polynomial := [((143957/250000),[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])]
def factor8 : Polynomial := [(-1,[4, 13]), (1,[1, 13]), (1,[12]), (-1,[1]), ((65933/200000),[])]
def factor9 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-93063/250000),[])]
def factor10 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((152397/200000),[])]
def factor12 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[6, 13]), (-1,[5, 6]), (-1,[7, 12]), (1,[5, 12]), ((-171999/500000),[])]
def factor15 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-207063/1000000),[])]
def factor16 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-170421/1000000),[])]
def factor18 : Polynomial := [(1,[1, 9]), (-1,[0, 1]), (1,[0, 8]), ((-38741/200000),[])]
def factor19 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-279/1000),[])]
def factor20 : Polynomial := [(1,[8, 13]), (-1,[5, 8]), (-1,[9, 12]), (1,[5, 12]), ((-34783/250000),[])]
def factor21 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-12919/125000),[])]
def factor22 : Polynomial := [(-1,[4, 9]), (-1,[5, 8]), (1,[4, 5]), (1,[8]), ((-4403/31250),[])]
def factor23 : Polynomial := [(-1,[8, 13]), (1,[2, 13]), (1,[9, 12]), (-1,[2, 9]), ((-23611/100000),[])]
def factor24 : Polynomial := [(-1,[8, 13]), (1,[7, 8]), (1,[6, 13]), (1,[9, 12]), (-1,[6, 9]), (-1,[7, 12]), ((-112761/1000000),[])]
def factor25 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor26 : Polynomial := [(-1,[4, 7]), (1,[0, 4]), (1,[6]), (-1,[0, 6]), ((-201097/500000),[])]
def factor27 : Polynomial := [(-1,[4, 9]), (1,[0, 4]), (1,[8]), (-1,[0, 8]), ((-93/1000),[])]
def factor28 : Polynomial := [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1]), ((-93/1000),[])]
def factor29 : Polynomial := [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12]), ((-388071/1000000),[])]
def factor31 : Polynomial := [(1,[8, 13]), (-1,[0, 8]), (-1,[9, 12]), (1,[0, 12]), ((-64949/500000),[])]
def factor32 : Polynomial := [(1,[5]),(-1,[3])]
def factor33 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor35 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation36
def terms : SignedPoly := earSupportTerms (5,9,1,6,3) true (143113369/100000000)
end CoordinateRelation36
def factor36 : Polynomial := [((175629/500000),[4, 13]), ((107987569/100000000),[2, 13]), ((-175629/500000),[12]), ((-107987569/100000000),[2]), ((-143113369/100000000),[6, 13]), ((143113369/100000000),[6]), ((143113369/100000000),[7, 12]), ((-143113369/100000000),[4, 7])]
def factor37 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor38 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-187017/1000000),[])]
def factor39 : Polynomial := [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), ((907/1000),[]), (1,[3, 12])]
def factor40 : Polynomial := [(1,[1, 7]), (-1,[0, 1]), (1,[0, 6]), ((-125339/1000000),[])]
def factor41 : Polynomial := [(1,[4, 9]), (-1,[3, 4]), (-1,[9]), (-1,[8]), ((763299/1000000),[]), (1,[3, 8])]
def factor42 : Polynomial := [(1,[6, 9]), (-1,[6]), (-1,[4, 9]), (-1,[7, 8]), (1,[4, 7]), (1,[8]), ((211539/1000000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state86, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨28, true, (310051/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)
    change (((310051/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨29, true, (416603/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)
    change (((416603/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨38, true, (31031/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((31031/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨39, true, (178047/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,9) true hs (by decide) (by decide +kernel)
    change (((178047/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (393063/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((393063/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (431133/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((431133/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (71169/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((71169/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨245, true, (106043/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)
    change (((106043/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,5)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, false, (65933/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (2,5,9)) ≤ (((65933/200000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (93063/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((93063/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (152397/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((152397/200000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨169, true, (171999/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,9) true hs (by decide) (by decide +kernel)
    change (((171999/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (207063/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((207063/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (170421/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((170421/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨27, true, (38741/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,7) true hs (by decide) (by decide +kernel)
    change (((38741/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨179, true, (34783/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,9) true hs (by decide) (by decide +kernel)
    change (((34783/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,9)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (12919/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((12919/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨157, true, (4403/31250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,7) true hs (by decide) (by decide +kernel)
    change (((4403/31250):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,7)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨379, true, (23611/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) false hs (by decide) (by decide +kernel)
    change (((23611/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨679, true, (112761/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) false hs (by decide) (by decide +kernel)
    change (((112761/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨56, true, (201097/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,6) false hs (by decide) (by decide +kernel)
    change (((201097/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,6)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨256, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨69, true, (388071/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,9) true hs (by decide) (by decide +kernel)
    change (((388071/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,9)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨79, true, (64949/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,9) true hs (by decide) (by decide +kernel)
    change (((64949/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,9)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := ear_support_clause hs 5 9 1 6 3 true (3049/10000) (1173/2000) (3049/10000) (143113369/100000000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (5,9,1) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨159, true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (9,1,6) true (1173/2000) (171999/500000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨169, true, (171999/500000)⟩) (by decide +kernel)))
      (square_floor hs (1,6,3) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨136, true, (93/1000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation36.terms) hs (by decide +kernel) hr
    have hU := hb (⟨356, false, (175629/500000)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,6)) ≤ (((175629/500000):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds true (Bracket.eval W (3,5,9)) :=
      Bracket.read_sound (b := (3,5,9)) (sg := true) hs (by decide +kernel)
    have hy : 0 ≤ sgArea true (Bracket.eval W (3,5,9)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor36
    norm_num [CoordinateRelation36.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (187017/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((187017/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨459, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,9)) at he
    rw [← hsg] at he
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨26, true, (125339/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,6) true hs (by decide) (by decide +kernel)
    change (((125339/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,6)) at he
    rw [← hsg] at he
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨457, true, (236701/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)
    change (((236701/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,7)) at he
    rw [← hsg] at he
    unfold factor41
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨567, false, (211539/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) false hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (5,6,7)) ≤ (((211539/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor42
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((653/3125),(32973/100000)), ((19543/62500),(354917/1000000)), ((785097/1000000),(411367/500000)), ((659001/1000000),(47677/62500)), ((88961/125000),(379289/500000)), ((170699/250000),(181633/250000)), ((230029/500000),(1953/4000)), ((2849/15625),(207231/1000000)), ((30107/100000),(6803/20000)), ((547009/1000000),(16147/25000)), ((95687/100000),1), ((138241/500000),(104649/250000)), ((209251/500000),(29087/62500)), ((122549/125000),1)]

def box0 : Box := [((2681/20000),(403337/1000000)), ((3371/12500),(225533/500000)), ((366667/500000),(211613/250000)), ((112671/200000),(211613/250000)), ((112671/200000),(211613/250000)), ((119683/200000),(433851/500000)), ((299677/1000000),(594819/1000000)), ((148227/1000000),(413433/1000000)), ((65997/500000),(480063/1000000)), ((395441/1000000),(151661/200000)), ((903481/1000000),1), ((60349/250000),(524239/1000000)), ((7759/40000),(31657/55000)), ((884277/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(2681/20000)⟩, ⟨1,1,true,(3371/12500)⟩, ⟨1,12,true,(7759/40000)⟩, ⟨2,11,true,(60349/250000)⟩, ⟨3,2,true,(366667/500000)⟩, ⟨3,13,true,(884277/1000000)⟩, ⟨4,0,false,(403337/1000000)⟩, ⟨4,5,true,(119683/200000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmmpmpppm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((2681/20000),(403337/1000000)), ((3371/12500),(415319/1000000)), ((366667/500000),(105787/125000)), ((295073/500000),(211613/250000)), ((112671/200000),(406559/500000)), ((616959/1000000),(433851/500000)), ((299677/1000000),(594819/1000000)), ((148227/1000000),(413433/1000000)), ((65997/500000),(480063/1000000)), ((395441/1000000),(151661/200000)), ((919253/1000000),1), ((60349/250000),(524239/1000000)), ((345513/1000000),(31657/55000)), ((884277/1000000),1)]
def cutGroup1 : List Cut := [⟨5,1,false,(415319/1000000)⟩, ⟨6,5,true,(616959/1000000)⟩, ⟨7,4,false,(406559/500000)⟩, ⟨8,12,true,(39941/200000)⟩, ⟨9,12,true,(345513/1000000)⟩, ⟨10,2,false,(105787/125000)⟩, ⟨10,3,true,(295073/500000)⟩, ⟨10,10,true,(919253/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((2681/20000),(403337/1000000)), ((3371/12500),(415319/1000000)), ((366667/500000),(105787/125000)), ((295073/500000),(407361/500000)), ((294153/500000),(406559/500000)), ((616959/1000000),(160223/200000)), ((299677/1000000),(594819/1000000)), ((32257/200000),(41329/100000)), ((65997/500000),(480063/1000000)), ((395441/1000000),(151661/200000)), ((919253/1000000),1), ((60349/250000),(248851/500000)), ((345513/1000000),(22813/40000)), ((55881/62500),1)]
def cutGroup2 : List Cut := [⟨10,11,false,(248851/500000)⟩, ⟨11,3,false,(407361/500000)⟩, ⟨12,4,true,(294153/500000)⟩, ⟨12,5,false,(160223/200000)⟩, ⟨12,12,false,(22813/40000)⟩, ⟨12,13,true,(55881/62500)⟩, ⟨13,7,true,(32257/200000)⟩, ⟨14,7,false,(41329/100000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((2681/20000),(403337/1000000)), ((3371/12500),(415319/1000000)), ((366667/500000),(105787/125000)), ((295073/500000),(407361/500000)), ((294153/500000),(406559/500000)), ((616959/1000000),(160223/200000)), ((87159/250000),(559827/1000000)), ((32257/200000),(99347/250000)), ((30987/200000),(480063/1000000)), ((483857/1000000),(373241/500000)), ((919253/1000000),1), ((60349/250000),(248851/500000)), ((345513/1000000),(22813/40000)), ((55881/62500),1)]
def cutGroup3 : List Cut := [⟨15,6,true,(310409/1000000)⟩, ⟨16,6,false,(559827/1000000)⟩, ⟨16,7,false,(99347/250000)⟩, ⟨17,6,true,(87159/250000)⟩, ⟨18,9,true,(100881/250000)⟩, ⟨19,9,true,(483857/1000000)⟩, ⟨20,9,false,(373241/500000)⟩, ⟨21,8,true,(30987/200000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((2681/20000),(403337/1000000)), ((3371/12500),(415319/1000000)), ((366667/500000),(105787/125000)), ((295073/500000),(407361/500000)), ((294153/500000),(406559/500000)), ((616959/1000000),(160223/200000)), ((414069/1000000),(559827/1000000)), ((32257/200000),(63901/200000)), ((235259/1000000),(108173/250000)), ((483857/1000000),(136819/200000)), ((919253/1000000),1), ((60349/250000),(248851/500000)), ((345513/1000000),(22813/40000)), ((55881/62500),1)]
def cutGroup4 : List Cut := [⟨22,9,false,(372629/500000)⟩, ⟨23,8,false,(29791/62500)⟩, ⟨24,8,false,(108173/250000)⟩, ⟨25,9,false,(714003/1000000)⟩, ⟨26,7,false,(63901/200000)⟩, ⟨27,8,true,(235259/1000000)⟩, ⟨27,9,false,(136819/200000)⟩, ⟨28,6,true,(414069/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((32257/200000),(403337/1000000)), ((3371/12500),(415319/1000000)), ((366667/500000),(416923/500000)), ((295073/500000),(160223/200000)), ((295073/500000),(406559/500000)), ((616959/1000000),(160223/200000)), ((83807/200000),(559827/1000000)), ((32257/200000),(63901/200000)), ((132167/500000),(429903/1000000)), ((483857/1000000),(136819/200000)), ((919253/1000000),1), ((60349/250000),(90473/200000)), ((345513/1000000),(22813/40000)), ((55881/62500),1)]
def cutGroup5 : List Cut := [⟨29,8,false,(429903/1000000)⟩, ⟨30,6,true,(83807/200000)⟩, ⟨31,8,true,(132167/500000)⟩, ⟨32,3,false,(160223/200000)⟩, ⟨33,0,true,(32257/200000)⟩, ⟨34,2,false,(416923/500000)⟩, ⟨34,11,false,(90473/200000)⟩, ⟨35,4,true,(295073/500000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((653/3125),(403337/1000000)), ((19543/62500),(415319/1000000)), ((374831/500000),(416923/500000)), ((295073/500000),(160223/200000)), ((295073/500000),(406559/500000)), ((616959/1000000),(160223/200000)), ((83807/200000),(559827/1000000)), ((32257/200000),(245441/1000000)), ((132167/500000),(429903/1000000)), ((483857/1000000),(136819/200000)), ((919253/1000000),1), ((138241/500000),(90473/200000)), ((209251/500000),(22813/40000)), ((920137/1000000),1)]
def cutGroup6 : List Cut := [⟨36,7,false,(245441/1000000)⟩, ⟨37,0,true,(32969/200000)⟩, ⟨0,0,true,(653/3125)⟩, ⟨1,1,true,(19543/62500)⟩, ⟨1,12,true,(209251/500000)⟩, ⟨2,11,true,(138241/500000)⟩, ⟨3,2,true,(374831/500000)⟩, ⟨3,13,true,(920137/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((653/3125),(32973/100000)), ((19543/62500),(389659/1000000)), ((1211/1600),(416923/500000)), ((295073/500000),(160223/200000)), ((605519/1000000),(379289/500000)), ((170699/250000),(160223/200000)), ((83807/200000),(559827/1000000)), ((32257/200000),(245441/1000000)), ((132167/500000),(429903/1000000)), ((483857/1000000),(136819/200000)), ((919253/1000000),1), ((138241/500000),(90473/200000)), ((209251/500000),(22813/40000)), ((920137/1000000),1)]
def cutGroup7 : List Cut := [⟨4,0,false,(32973/100000)⟩, ⟨4,5,true,(136069/200000)⟩, ⟨5,1,false,(402713/1000000)⟩, ⟨6,1,false,(389659/1000000)⟩, ⟨6,2,true,(1211/1600)⟩, ⟨6,5,true,(170699/250000)⟩, ⟨7,4,false,(379289/500000)⟩, ⟨38,4,true,(605519/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((653/3125),(32973/100000)), ((19543/62500),(389659/1000000)), ((1211/1600),(411367/500000)), ((659001/1000000),(783227/1000000)), ((88961/125000),(379289/500000)), ((170699/250000),(160223/200000)), ((83807/200000),(559827/1000000)), ((32257/200000),(245441/1000000)), ((132167/500000),(429903/1000000)), ((483857/1000000),(136819/200000)), ((95687/100000),1), ((138241/500000),(104649/250000)), ((209251/500000),(67799/125000)), ((920137/1000000),1)]
def cutGroup8 : List Cut := [⟨10,2,false,(411367/500000)⟩, ⟨10,3,true,(659001/1000000)⟩, ⟨10,10,true,(95687/100000)⟩, ⟨10,11,false,(104649/250000)⟩, ⟨11,3,false,(787423/1000000)⟩, ⟨39,3,false,(783227/1000000)⟩, ⟨39,12,false,(67799/125000)⟩, ⟨12,4,true,(88961/125000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((653/3125),(32973/100000)), ((19543/62500),(389659/1000000)), ((785097/1000000),(411367/500000)), ((659001/1000000),(783227/1000000)), ((88961/125000),(379289/500000)), ((170699/250000),(181633/250000)), ((230029/500000),(1953/4000)), ((2849/15625),(207231/1000000)), ((132167/500000),(429903/1000000)), ((483857/1000000),(136819/200000)), ((95687/100000),1), ((138241/500000),(104649/250000)), ((209251/500000),(29087/62500)), ((122549/125000),1)]
def cutGroup9 : List Cut := [⟨12,5,false,(181633/250000)⟩, ⟨12,12,false,(29087/62500)⟩, ⟨12,13,true,(122549/125000)⟩, ⟨40,6,true,(230029/500000)⟩, ⟨13,7,true,(2849/15625)⟩, ⟨16,2,true,(785097/1000000)⟩, ⟨16,6,false,(1953/4000)⟩, ⟨16,7,false,(207231/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((653/3125),(32973/100000)), ((19543/62500),(354917/1000000)), ((785097/1000000),(411367/500000)), ((659001/1000000),(47677/62500)), ((88961/125000),(379289/500000)), ((170699/250000),(181633/250000)), ((230029/500000),(1953/4000)), ((2849/15625),(207231/1000000)), ((30107/100000),(6803/20000)), ((547009/1000000),(331471/500000)), ((95687/100000),1), ((138241/500000),(104649/250000)), ((209251/500000),(29087/62500)), ((122549/125000),1)]
def cutGroup10 : List Cut := [⟨17,1,false,(354917/1000000)⟩, ⟨19,9,true,(547009/1000000)⟩, ⟨41,3,false,(47677/62500)⟩, ⟨41,8,false,(400549/1000000)⟩, ⟨20,9,false,(331471/500000)⟩, ⟨23,8,false,(78231/200000)⟩, ⟨42,8,true,(30107/100000)⟩, ⟨24,8,false,(6803/20000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def cutGroup11 : List Cut := [⟨25,9,false,(16147/25000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmmpmpppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state86, e.Holds (areaVars W)) :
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

theorem coordinate_false (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmmpmpppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state86, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor27.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor27 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hbox : BoundsRpmmpmpppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9))) : False := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFP hBQS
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
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hkept14 := retain_endpoints hstate13 retainChecked14
  have hstate14 := replayWithCorners_sound hs hx hr hkept14 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hkept19 := retain_endpoints hstate18 retainChecked19
  have hstate19 := replayWithCorners_sound hs hx hr hkept19 checked19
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
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hkept37 := retain_endpoints hstate36 retainChecked37
  have hstate37 := replayWithCorners_sound hs hx hr hkept37 checked37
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
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hkept55 := retain_endpoints hstate54 retainChecked55
  have hstate55 := replayWithCorners_sound hs hx hr hkept55 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hkept60 := retain_endpoints hstate59 retainChecked60
  have hstate60 := replayWithCorners_sound hs hx hr hkept60 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hkept64 := retain_endpoints hstate63 retainChecked64
  have hstate64 := replayWithCorners_sound hs hx hr hkept64 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hkept69 := retain_endpoints hstate68 retainChecked69
  have hstate69 := replayWithCorners_sound hs hx hr hkept69 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hkept73 := retain_endpoints hstate72 retainChecked73
  have hstate73 := replayWithCorners_sound hs hx hr hkept73 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  have hkept77 := retain_endpoints hstate76 retainChecked77
  have hstate77 := replayWithCorners_sound hs hx hr hkept77 checked77
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  have hkept80 := retain_endpoints hstate79 retainChecked80
  have hstate80 := replayWithCorners_sound hs hx hr hkept80 checked80
  have hstate81 := replayWithCorners_sound hs hx hr hstate80 checked81
  have hstate82 := replayWithCorners_sound hs hx hr hstate81 checked82
  have hkept83 := retain_endpoints hstate82 retainChecked83
  have hstate83 := replayWithCorners_sound hs hx hr hkept83 checked83
  have hstate84 := replayWithCorners_sound hs hx hr hstate83 checked84
  have hstate85 := replayWithCorners_sound hs hx hr hstate84 checked85
  have hstate86 := replayWithCorners_sound hs hx hr hstate85 checked86
  exact coordinate_false p hbox hs hstate86


end Stage0

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9))) : False := by
  have hbox := BoundsRpmmpmpppm.bounds_hold p hc  hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFP
  exact Stage0.excluded p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFP hBQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_SH.Rpmmpmpppmm
