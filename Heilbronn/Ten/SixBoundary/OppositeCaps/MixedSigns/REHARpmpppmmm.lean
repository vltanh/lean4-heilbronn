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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.REHABoundsRpmppp

/-! The scalar contradiction of the HA/RE route Rpmpppmmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rpmpppmmm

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

def facts : List SFact := [Bracket.fact (9,2,7) true, Bracket.fact (5,7,0) false, Bracket.fact (6,4,0) false, Bracket.fact (7,8,9) true, Bracket.fact (6,8,1) true, Bracket.fact (6,8,9) true, Bracket.fact (3,7,5) false, Bracket.fact (3,6,9) false, Bracket.fact (7,9,4) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,5) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) true, Bracket.fact (0,4,7) false, Bracket.fact (0,6,9) true, Bracket.fact (2,4,7) true, Bracket.fact (2,5,7) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,7,9) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : BoundsRpmppp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) true :: Bracket.fact (0,4,7) false :: Bracket.fact (0,6,9) true :: Bracket.fact (2,4,7) true :: Bracket.fact (2,5,7) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,7,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) true hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) false hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,9) true hAPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) true hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) false hCQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-2743085192729/125500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((8803475957931/251000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,7,9) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (2,4,6) true) := by
    apply Bracket.fact_intro (2,4,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 2 4 6 false
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((-81929881/1575025000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (2,4,6) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((74281782819/6902500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,1,7) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-1783559391781/31375000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,6,8) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-112397/1000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (3,5,6) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((321228242283/25100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (4,6,9) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-3635903483219/31375000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (5,6,8) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((4419087479447/62750000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (5,7,8) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  let tb17 := (Bracket.fact (7,8,9) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (3,7,5) false) :: (Bracket.fact (3,6,9) false) :: (Bracket.fact (7,9,4) false) :: (Bracket.fact (2,7,8) false) :: (Bracket.fact (2,6,5) false) :: tb9
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central false, .hull 3, false, false⟩, ⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨4, .central true, .hull 2, .hull 4, false, false⟩, ⟨6, .hull 4, .central false, .hull 3, false, false⟩, ⟨5, .hull 5, .central true, .hull 4, false, false⟩, ⟨6, .hull 5, .central false, .hull 3, false, true⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨6, .hull 5, .central true, .hull 4, false, true⟩]) ht9 (by rfl)
  let tb19 := (Bracket.fact (5,7,0) false) :: (Bracket.fact (6,4,0) false) :: tb17
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨0, .central false, .hull 4, .hull 5, false, false⟩, ⟨0, .hull 5, .central true, .hull 4, false, false⟩]) ht17 (by rfl)
  have hf19 : SFact.Holds W (Bracket.fact (9,2,7) true) := by
    apply Bracket.fact_intro (9,2,7) true
    exact p.entry_cap_outside (k := 6) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb20 := (Bracket.fact (9,2,7) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  exact ht20

def seeds : List Endpoint := [⟨689, false, (10270321702988577/15750250000000000)⟩, ⟨148, false, (189/251)⟩, ⟨457, false, (211235993477/500000000000)⟩, ⟨369, false, (38776082281827/62750000000000)⟩, ⟨128, false, (26152696417/31500500000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (26405392173/31500500000)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (52244304203/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010428613/31500500000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (32144831328029/125500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (22562911/50200000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨58, true, (178714547/630010000)⟩, ⟨56, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (5490071387/31500500000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (6,8,9) true (10270321702988577/15750250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 6 8 9 true
              [(1,[10, 13]), (-1,[7, 10]), (-1,[6, 13]), (-1,[11, 12]), (1,[6, 11]), (1,[7, 12])] ((10270321702988577/15750250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,7) true (211235993477/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 4 5 7 true
              [(1,[4, 9]), (-1,[3, 4]), (-1,[9]), (-1,[8]), (1,[]), (1,[3, 8])] ((211235993477/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,6,9) false (38776082281827/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 3 6 9 false
              [(-1,[6, 13]), (1,[2, 13]), (1,[7, 12]), (-1,[2, 7])] ((38776082281827/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (26152696417/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((26152696417/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (26405392173/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((26405392173/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (52244304203/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((52244304203/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (26010428613/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((26010428613/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,2,4) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (32144831328029/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-32144831328029/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (22562911/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-22562911/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,5) true (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-556731883/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (178714547/630010000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-178714547/630010000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (5490071387/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-5490071387/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def terms : SignedPoly := [((-10137/20000),[]), (1,[(9,0,3)]), (1,[(0,6,7)]), (1,[(3,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C0

namespace C1
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,5,1)]), (-1,[(5,6,7)]), (-1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C1

namespace C2
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,2,3,8,9⟩
def clause : Clause := [[(-1,[23, 89]), (1,[28, 39]), (-1,[29, 38])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,3,5,6,9⟩
def clause : Clause := [[(-1,[35, 69]), (1,[36, 59]), (-1,[39, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,5,6,8,9⟩
def clause : Clause := [[(-1,[56, 89]), (-1,[58, 69]), (1,[59, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨2,4,5,1,7⟩
def clause : Clause := [[(-1,[245, 127]), (-1,[124, 257]), (1,[247, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,0,2,8,9⟩
def clause : Clause := [[(-1,[23, 389]), (1,[38, 239]), (-1,[39, 238])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,0,4,8,9⟩
def clause : Clause := [[(1,[34, 389]), (-1,[38, 349]), (-1,[39, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(1,[123, 146]), (-1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,2,3,5,6⟩
def clause : Clause := [[(1,[123, 156]), (-1,[125, 136]), (-1,[126, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨7,0,2,4,1⟩
def clause : Clause := [[(1,[27, 147]), (-1,[47, 127]), (-1,[17, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨8,0,4,5,9⟩
def clause : Clause := [[(-1,[48, 589]), (1,[58, 489]), (-1,[89, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨9,0,3,7,8⟩
def clause : Clause := [[(1,[39, 789]), (-1,[79, 389]), (-1,[89, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨9,0,4,5,8⟩
def clause : Clause := [[(1,[49, 589]), (-1,[59, 489]), (-1,[89, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 5 2 3 1 6
def clause : Clause := [[(-1,[123, 56]), (-1,[136, 25]), (-1,[126, 35]), (1,[236, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 6 2 4 5 1
def clause : Clause := [[(-1,[245, 16]), (-1,[145, 26]), (1,[125, 46]), (-1,[124, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 7 2 4 5 1
def clause : Clause := [[(-1,[245, 17]), (-1,[145, 27]), (-1,[125, 47]), (1,[124, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 9 2 4 5 1
def clause : Clause := [[(-1,[245, 19]), (-1,[145, 29]), (1,[125, 49]), (-1,[124, 59])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 5 0 4 1 7
def clause : Clause := [[(-1,[14, 257]), (1,[147, 25]), (-1,[17, 245]), (-1,[47, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 5 0 4 7 9
def clause : Clause := [[(-1,[47, 259]), (1,[479, 25]), (-1,[79, 245]), (-1,[49, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 1 0 5 6 9
def clause : Clause := [[(-1,[56, 139]), (1,[569, 13]), (-1,[69, 135]), (-1,[59, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 9 0 6 7 8
def clause : Clause := [[(-1,[67, 389]), (-1,[678, 39]), (1,[78, 369]), (-1,[68, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 9 4 6 7 8
def clause : Clause := [[(-1,[467, 389]), (-1,[678, 349]), (1,[478, 369]), (-1,[468, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 6 7 0 3 8 9
def clause : Clause := [[(-1,[38, 679]), (-1,[389, 67]), (1,[89, 367]), (-1,[39, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 6 7 2 3 4 8
def clause : Clause := [[(-1,[234, 678]), (-1,[348, 267]), (1,[248, 367]), (-1,[238, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 6 7 2 4 5 1
def clause : Clause := [[(-1,[245, 167]), (-1,[145, 267]), (-1,[125, 467]), (1,[124, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 6 8 0 3 7 9
def clause : Clause := [[(1,[37, 689]), (-1,[379, 68]), (-1,[79, 368]), (-1,[39, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,2,4,7)
def clause : Clause := [[(1,[24]), (-1,[47]), (-1,[27]), (-1,[247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (-1,[78]), (1,[48]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,5,1,6)
def clause : Clause := [[(1,[15]), (-1,[16]), (-1,[56]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,5,6,9)
def clause : Clause := [[(-1,[56]), (-1,[69]), (1,[59]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(1,[246]), (-1,[267]), (-1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [[(-1,[567]), (-1,[578]), (1,[568]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (6,7,8,9)
def clause : Clause := [[(-1,[678]), (1,[689]), (-1,[679]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.supportPent (5,6,0,7,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C41

namespace C42
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,1)]), (-1,[(4,6,7)]), (-1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C42

namespace C43
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (0,3,4) 7
def clause : Clause := [[(1,[34]), (-1,[37]), (-1,[347]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (0,4,1) 6
def clause : Clause := [[(1,[14]), (-1,[46]), (-1,[146]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (0,4,8) 7
def clause : Clause := [[(1,[48]), (-1,[47]), (-1,[478]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (2,3,9) 7
def clause : Clause := [[(1,[239]), (-1,[237]), (-1,[379]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (4,6,8) 7
def clause : Clause := [[(1,[468]), (-1,[467]), (-1,[678]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (5,6,8) 7
def clause : Clause := [[(1,[568]), (-1,[567]), (-1,[678]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨5,4,6,8,9⟩
def clause : Clause := [[(1,[456, 589]), (-1,[458, 569]), (-1,[459, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨1,2,5,6,7⟩
def clause : Clause := [[(-1,[125, 167]), (-1,[126, 157]), (1,[127, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨9,0,3,4,5⟩
def clause : Clause := [[(-1,[39, 459]), (1,[49, 359]), (-1,[59, 349])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.six 0 4 6 7 8 9
def clause : Clause := [[(-1,[678, 49]), (-1,[789, 46]), (-1,[689, 47]), (1,[679, 48])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.six 0 5 2 1 6 7
def clause : Clause := [[(-1,[126, 57]), (-1,[167, 25]), (1,[267, 15]), (-1,[127, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.six 0 7 4 5 8 9
def clause : Clause := [[(-1,[458, 79]), (-1,[589, 47]), (1,[489, 57]), (-1,[459, 78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.six 2 1 0 4 5 6
def clause : Clause := [[(-1,[45, 126]), (-1,[456, 12]), (-1,[56, 124]), (1,[46, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 4 7 0 3 5 9
def clause : Clause := [[(1,[35, 479]), (-1,[359, 47]), (-1,[59, 347]), (-1,[39, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (1,[79]), (-1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (2,5,6,7)
def clause : Clause := [[(1,[256]), (-1,[267]), (-1,[257]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (0,2,9) 6
def clause : Clause := [[(1,[29]), (-1,[26]), (-1,[269]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (6,8,9) 7
def clause : Clause := [[(1,[689]), (-1,[678]), (-1,[789]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨0,2,5,6,9⟩
def clause : Clause := [[(-1,[25, 69]), (1,[26, 59]), (-1,[29, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨7,0,2,5,1⟩
def clause : Clause := [[(1,[27, 157]), (-1,[57, 127]), (-1,[17, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.affine (0,2,6,9)
def clause : Clause := [[(-1,[26]), (-1,[69]), (1,[29]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 0 5 6 7 8 9
def clause : Clause := [[(-1,[678, 59]), (-1,[789, 56]), (-1,[689, 57]), (1,[679, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C71

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨signed_clause hs C0.terms (by
      have hS := p.triangle_spread (i := 6) (j := 0) (k := 2) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 9) (b := 0) (c := 3) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 0) (c := 3) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 3)| ≤ sarea (W 9) (W 0) (W 3) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C0.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 3) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C1.terms (by
      have hS := p.triangle_spread (i := 1) (j := 5) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 5) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 5) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 5)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 2) (W 5) (W 1) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 5) := Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C1.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 5) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,6,0,7,4) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C42.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 2) (W 4) (W 1) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 4) := Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C42.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    signed_clause hs C71.terms (by simpa [C71.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [16, 65], ⟨367, false, (57353/250000)⟩⟩, ⟨.polynomial 1, [6, 26], ⟨567, false, (5987/25000)⟩⟩, ⟨.polynomial 2, [9, 58, 52], ⟨147, false, (100899/200000)⟩⟩, ⟨.polynomial 3, [86, 65, 82, 80, 19], ⟨28, true, (109119/1000000)⟩⟩, ⟨.polynomial 4, [82, 68, 80, 75, 15], ⟨36, true, (172429/1000000)⟩⟩, ⟨.polynomial 5, [76, 67, 75, 69, 16], ⟨68, true, (34441/250000)⟩⟩, ⟨.polynomial 6, [67, 61, 66, 63, 10], ⟨234, true, (1703/15625)⟩⟩, ⟨.polynomial 7, [65, 57, 64, 60, 12], ⟨247, true, (26061/200000)⟩⟩]
def state0 : List Endpoint := [⟨247, true, (26061/200000)⟩, ⟨234, true, (1703/15625)⟩, ⟨68, true, (34441/250000)⟩, ⟨36, true, (172429/1000000)⟩, ⟨28, true, (109119/1000000)⟩, ⟨147, false, (100899/200000)⟩, ⟨567, false, (5987/25000)⟩, ⟨367, false, (57353/250000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [91, 42, 84, 68, 16], ⟨38, true, (243/2500)⟩⟩, ⟨.polynomial 9, [0, 51, 85, 52, 28], ⟨389, true, (27079/250000)⟩⟩, ⟨.polynomial 10, [67, 49, 61, 54, 19], ⟨146, true, (80563/500000)⟩⟩, ⟨.polynomial 11, [65, 50, 62, 52, 20], ⟨156, true, (172429/1000000)⟩⟩, ⟨.polynomial 12, [69, 40, 61, 45, 17], ⟨149, true, (117951/1000000)⟩⟩, ⟨.polynomial 13, [86, 63, 80, 5, 10], ⟨27, true, (123493/1000000)⟩⟩, ⟨.polynomial 14, [86, 40, 76, 46, 26], ⟨489, true, (103239/1000000)⟩⟩, ⟨.polynomial 15, [78, 5, 77, 50, 31], ⟨789, true, (3571/31250)⟩⟩]
def state1 : List Endpoint := [⟨789, true, (3571/31250)⟩, ⟨489, true, (103239/1000000)⟩, ⟨27, true, (123493/1000000)⟩, ⟨149, true, (117951/1000000)⟩, ⟨156, true, (172429/1000000)⟩, ⟨146, true, (80563/500000)⟩, ⟨389, true, (27079/250000)⟩, ⟨38, true, (243/2500)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [85, 1, 78, 47, 30], ⟨589, true, (111357/1000000)⟩⟩, ⟨.polynomial 17, [78, 88, 56, 99, 68, 95, 30], ⟨236, true, (30653/200000)⟩⟩, ⟨.polynomial 18, [76, 86, 51, 98, 75, 89, 23], ⟨46, true, (3387/31250)⟩⟩, ⟨.polynomial 19, [77, 86, 52, 5, 73, 92, 26], ⟨57, true, (142181/1000000)⟩⟩, ⟨.polynomial 20, [78, 86, 53, 99, 77, 89, 25], ⟨49, true, (72387/250000)⟩⟩, ⟨.polynomial 21, [95, 74, 88, 79, 94, 75, 41], ⟨147, true, (19611/100000)⟩⟩, ⟨.polynomial 22, [95, 74, 85, 80, 1, 75, 42], ⟨479, true, (141597/1000000)⟩⟩, ⟨.polynomial 23, [94, 60, 87, 64, 92, 62, 40], ⟨569, true, (30653/200000)⟩⟩]
def state2 : List Endpoint := [⟨569, true, (30653/200000)⟩, ⟨479, true, (141597/1000000)⟩, ⟨147, true, (19611/100000)⟩, ⟨49, true, (72387/250000)⟩, ⟨57, true, (142181/1000000)⟩, ⟨46, true, (3387/31250)⟩, ⟨236, true, (30653/200000)⟩, ⟨589, true, (111357/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [89, 14, 47, 100, 18, 59, 27], ⟨78, true, (3537/25000)⟩⟩, ⟨.polynomial 25, [55, 15, 48, 67, 54, 60, 28], ⟨478, true, (48419/500000)⟩⟩, ⟨.polynomial 26, [17, 48, 16, 91, 102, 49, 36], ⟨367, true, (47721/500000)⟩⟩, ⟨.polynomial 27, [20, 50, 70, 75, 87, 57, 26], ⟨248, true, (23917/200000)⟩⟩, ⟨.polynomial 28, [86, 53, 61, 76, 82, 58, 35], ⟨567, true, (25947/250000)⟩⟩, ⟨.polynomial 29, [64, 23, 92, 65, 105, 52, 29], ⟨37, true, (158419/1000000)⟩⟩, ⟨.polynomial 30, [16, 103, 22], ⟨24, true, (173399/500000)⟩⟩, ⟨.polynomial 31, [26, 47, 95], ⟨369, false, (563833/1000000)⟩⟩]
def state3 : List Endpoint := [⟨369, false, (563833/1000000)⟩, ⟨24, true, (173399/500000)⟩, ⟨37, true, (158419/1000000)⟩, ⟨567, true, (25947/250000)⟩, ⟨248, true, (23917/200000)⟩, ⟨367, true, (47721/500000)⟩, ⟨478, true, (48419/500000)⟩, ⟨78, true, (3537/25000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [105, 7, 6], ⟨48, true, (165659/500000)⟩⟩, ⟨.polynomial 33, [104, 101, 21], ⟨15, true, (358429/1000000)⟩⟩, ⟨.polynomial 34, [105, 98, 10], ⟨59, true, (67853/200000)⟩⟩, ⟨.polynomial 35, [17, 86, 74], ⟨123, true, (67853/200000)⟩⟩, ⟨.polynomial 36, [28, 84, 66], ⟨246, true, (63261/200000)⟩⟩, ⟨.polynomial 37, [29, 83, 14], ⟨249, true, (182451/500000)⟩⟩, ⟨.polynomial 38, [43, 89, 26], ⟨256, false, (573901/1000000)⟩⟩, ⟨.polynomial 39, [10, 66, 62], ⟨568, true, (72447/250000)⟩⟩]
def state4 : List Endpoint := [⟨568, true, (72447/250000)⟩, ⟨256, false, (573901/1000000)⟩, ⟨249, true, (182451/500000)⟩, ⟨246, true, (63261/200000)⟩, ⟨123, true, (67853/200000)⟩, ⟨59, true, (67853/200000)⟩, ⟨15, true, (358429/1000000)⟩, ⟨48, true, (165659/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [63, 62, 24], ⟨689, true, (18767/62500)⟩⟩, ⟨.polynomial 41, [39, 43], ⟨456, false, (81591/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,1, false⟩, [63, 34, 115, 28, 8, 96, 75], ⟨157, true, (244763/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [63, 96, 23, 29, 10, 15, 75], ⟨478, true, (130599/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [61, 83, 112, 39, 119, 89, 77], ⟨456, true, (130661/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [61, 80, 108, 15, 120, 90, 76], ⟨457, true, (112379/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 5,6, false⟩, [61, 2, 21, 119, 117, 1, 6], ⟨567, true, (124381/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [60, 35, 115, 118, 120, 1, 25], ⟨467, true, (5513/50000)⟩⟩]
def state5 : List Endpoint := [⟨467, true, (5513/50000)⟩, ⟨567, true, (124381/1000000)⟩, ⟨457, true, (112379/1000000)⟩, ⟨456, true, (130661/1000000)⟩, ⟨478, true, (130599/1000000)⟩, ⟨157, true, (244763/1000000)⟩, ⟨456, false, (81591/200000)⟩, ⟨689, true, (18767/62500)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨467, true, (5513/50000)⟩, ⟨567, true, (124381/1000000)⟩, ⟨457, true, (112379/1000000)⟩, ⟨456, true, (130661/1000000)⟩, ⟨478, true, (130599/1000000)⟩, ⟨157, true, (244763/1000000)⟩, ⟨456, false, (81591/200000)⟩, ⟨689, true, (18767/62500)⟩, ⟨568, true, (72447/250000)⟩, ⟨256, false, (573901/1000000)⟩, ⟨249, true, (182451/500000)⟩, ⟨246, true, (63261/200000)⟩, ⟨123, true, (67853/200000)⟩, ⟨59, true, (67853/200000)⟩, ⟨15, true, (358429/1000000)⟩, ⟨369, false, (563833/1000000)⟩, ⟨24, true, (173399/500000)⟩, ⟨248, true, (23917/200000)⟩, ⟨367, true, (47721/500000)⟩, ⟨78, true, (3537/25000)⟩, ⟨569, true, (30653/200000)⟩, ⟨147, true, (19611/100000)⟩, ⟨57, true, (142181/1000000)⟩, ⟨46, true, (3387/31250)⟩, ⟨236, true, (30653/200000)⟩, ⟨589, true, (111357/1000000)⟩, ⟨789, true, (3571/31250)⟩, ⟨149, true, (117951/1000000)⟩, ⟨146, true, (80563/500000)⟩, ⟨389, true, (27079/250000)⟩, ⟨38, true, (243/2500)⟩, ⟨234, true, (1703/15625)⟩, ⟨36, true, (172429/1000000)⟩, ⟨28, true, (109119/1000000)⟩, ⟨367, false, (57353/250000)⟩, ⟨148, false, (189/251)⟩, ⟨128, false, (26152696417/31500500000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (26405392173/31500500000)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (52244304203/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010428613/31500500000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (32144831328029/125500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (22562911/50200000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (5490071387/31500500000)⟩, ⟨39, true, (347/500)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 20, 21, 23, 24, 26, 28, 29, 30, 31, 32, 35, 37, 38, 39, 41, 43, 44, 47, 49, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 76, 79, 80, 81, 83, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 105, 106, 107, 108, 110, 111, 112, 113, 115, 116, 119, 121, 123, 124, 126, 127, 128, 129, 131] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,5,9), 6, 8,9, true⟩, [43, 20, 84, 88, 42, 25], ⟨689, false, (613787/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [42, 65, 77, 25, 11, 68, 28], ⟨469, true, (8611/50000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 4,8, false⟩, [41, 30, 78, 13, 40, 37], ⟨468, false, (655997/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 0,5, false⟩, [40, 8, 78, 80, 55, 17], ⟨57, false, (34447/100000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,1, false⟩, [41, 9, 79, 81, 41], ⟨127, false, (501567/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [42, 10, 80, 82, 36, 75, 74], ⟨347, true, (151541/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,1, true⟩, [43, 11, 81, 83, 45, 67], ⟨147, false, (55871/125000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 1,9, true⟩, [16, 8, 80, 84, 81, 65, 63], ⟨179, true, (133311/1000000)⟩⟩]
def state6 : List Endpoint := [⟨179, true, (133311/1000000)⟩, ⟨147, false, (55871/125000)⟩, ⟨347, true, (151541/1000000)⟩, ⟨127, false, (501567/1000000)⟩, ⟨57, false, (34447/100000)⟩, ⟨468, false, (655997/1000000)⟩, ⟨469, true, (8611/50000)⟩, ⟨689, false, (613787/1000000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 4,1, false⟩, [3, 65, 81, 84, 86, 29], ⟨146, true, (165043/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 5,8, true⟩, [24, 63, 71, 27, 74, 17, 34], ⟨578, true, (64283/500000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,2, false⟩, [7, 65, 14, 10, 26, 104, 43], ⟨27, true, (131689/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,3, false⟩, [10, 37, 65, 66, 43, 41, 102], ⟨37, true, (201631/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,3, false⟩, [11, 38, 66, 67, 36, 93, 92], ⟨237, true, (66201/500000)⟩⟩, ⟨.polynomial 0, [98, 31], ⟨39, true, (173823/250000)⟩⟩, ⟨.polynomial 42, [14, 71], ⟨124, true, (71011/100000)⟩⟩, ⟨.polynomial 1, [16, 72], ⟨125, true, (724231/1000000)⟩⟩]
def state7 : List Endpoint := [⟨125, true, (724231/1000000)⟩, ⟨124, true, (71011/100000)⟩, ⟨39, true, (173823/250000)⟩, ⟨237, true, (66201/500000)⟩, ⟨37, true, (201631/1000000)⟩, ⟨27, true, (131689/1000000)⟩, ⟨578, true, (64283/500000)⟩, ⟨146, true, (165043/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 43, [5, 38, 93], ⟨25, true, (36687/100000)⟩⟩, ⟨.polynomial 44, [5, 106, 11], ⟨34, true, (111543/250000)⟩⟩, ⟨.polynomial 45, [41, 105, 9], ⟨14, true, (366427/1000000)⟩⟩, ⟨.polynomial 46, [108, 38, 23], ⟨48, true, (365079/1000000)⟩⟩, ⟨.polynomial 47, [43, 104, 18], ⟨49, true, (93401/250000)⟩⟩, ⟨.polynomial 48, [43, 40, 11], ⟨58, true, (412227/1000000)⟩⟩, ⟨.polynomial 49, [9, 93, 84], ⟨239, true, (159201/500000)⟩⟩, ⟨.polynomial 50, [86, 85, 15], ⟨139, true, (319311/1000000)⟩⟩]
def state8 : List Endpoint := [⟨139, true, (319311/1000000)⟩, ⟨239, true, (159201/500000)⟩, ⟨58, true, (412227/1000000)⟩, ⟨49, true, (93401/250000)⟩, ⟨48, true, (365079/1000000)⟩, ⟨14, true, (366427/1000000)⟩, ⟨34, true, (111543/250000)⟩, ⟨25, true, (36687/100000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨139, true, (319311/1000000)⟩, ⟨239, true, (159201/500000)⟩, ⟨58, true, (412227/1000000)⟩, ⟨49, true, (93401/250000)⟩, ⟨48, true, (365079/1000000)⟩, ⟨14, true, (366427/1000000)⟩, ⟨34, true, (111543/250000)⟩, ⟨25, true, (36687/100000)⟩, ⟨125, true, (724231/1000000)⟩, ⟨124, true, (71011/100000)⟩, ⟨39, true, (173823/250000)⟩, ⟨37, true, (201631/1000000)⟩, ⟨578, true, (64283/500000)⟩, ⟨147, false, (55871/125000)⟩, ⟨347, true, (151541/1000000)⟩, ⟨127, false, (501567/1000000)⟩, ⟨57, false, (34447/100000)⟩, ⟨467, true, (5513/50000)⟩, ⟨567, true, (124381/1000000)⟩, ⟨457, true, (112379/1000000)⟩, ⟨456, true, (130661/1000000)⟩, ⟨478, true, (130599/1000000)⟩, ⟨157, true, (244763/1000000)⟩, ⟨456, false, (81591/200000)⟩, ⟨689, true, (18767/62500)⟩, ⟨123, true, (67853/200000)⟩, ⟨59, true, (67853/200000)⟩, ⟨369, false, (563833/1000000)⟩, ⟨248, true, (23917/200000)⟩, ⟨78, true, (3537/25000)⟩, ⟨569, true, (30653/200000)⟩, ⟨57, true, (142181/1000000)⟩, ⟨46, true, (3387/31250)⟩, ⟨389, true, (27079/250000)⟩, ⟨367, false, (57353/250000)⟩, ⟨128, false, (26152696417/31500500000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (26405392173/31500500000)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (52244304203/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010428613/31500500000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (32144831328029/125500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (5490071387/31500500000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 17, 18, 19, 20, 24, 25, 26, 27, 28, 29, 30, 31, 36, 37, 39, 41, 43, 44, 46, 47, 53, 58, 60, 61, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 98, 99, 100, 101, 103, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 116, 117, 119, 120] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 51, [17, 21, 51], ⟨468, true, (333859/1000000)⟩⟩, ⟨.polynomial 52, [19, 13, 52], ⟨568, true, (345947/1000000)⟩⟩, ⟨.polynomial 4, [85, 78, 12, 82, 42], ⟨36, true, (172611/1000000)⟩⟩, ⟨.polynomial 5, [83, 77, 5, 79, 43], ⟨68, true, (155879/1000000)⟩⟩, ⟨.polynomial 6, [29, 32, 77, 13, 39], ⟨234, true, (128411/1000000)⟩⟩, ⟨.polynomial 7, [77, 74, 14, 76, 41], ⟨247, true, (13209/100000)⟩⟩, ⟨.polynomial 8, [92, 39, 16, 79, 44], ⟨38, true, (99251/1000000)⟩⟩, ⟨.polynomial 9, [0, 70, 17, 71, 55], ⟨389, true, (109097/1000000)⟩⟩]
def state9 : List Endpoint := [⟨389, true, (109097/1000000)⟩, ⟨38, true, (99251/1000000)⟩, ⟨247, true, (13209/100000)⟩, ⟨234, true, (128411/1000000)⟩, ⟨68, true, (155879/1000000)⟩, ⟨36, true, (172611/1000000)⟩, ⟨568, true, (345947/1000000)⟩, ⟨468, true, (333859/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 53, [64, 38, 63, 6, 31], ⟨589, true, (113803/1000000)⟩⟩, ⟨.polynomial 12, [18, 63, 77, 66, 45], ⟨149, true, (14967/125000)⟩⟩, ⟨.polynomial 54, [18, 63, 80, 32, 25], ⟨156, true, (179669/1000000)⟩⟩, ⟨.polynomial 13, [92, 80, 89, 5, 24], ⟨27, true, (70251/500000)⟩⟩, ⟨.polynomial 14, [16, 3, 86, 68, 53], ⟨489, true, (60519/500000)⟩⟩, ⟨.polynomial 55, [23, 68, 39, 76, 56], ⟨359, true, (180803/1000000)⟩⟩, ⟨.polynomial 15, [89, 6, 88, 72, 59], ⟨789, true, (22907/200000)⟩⟩, ⟨.polynomial 16, [41, 2, 89, 70, 58], ⟨589, true, (125983/1000000)⟩⟩]
def state10 : List Endpoint := [⟨589, true, (125983/1000000)⟩, ⟨789, true, (22907/200000)⟩, ⟨359, true, (180803/1000000)⟩, ⟨489, true, (60519/500000)⟩, ⟨27, true, (70251/500000)⟩, ⟨156, true, (179669/1000000)⟩, ⟨149, true, (14967/125000)⟩, ⟨589, true, (113803/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 56, [67, 19, 1, 48, 40, 97, 60], ⟨679, true, (19943/200000)⟩⟩, ⟨.polynomial 17, [42, 97, 77, 24, 87, 100, 59], ⟨236, true, (174139/1000000)⟩⟩, ⟨.polynomial 57, [88, 49, 71, 25, 87, 98, 60], ⟨267, true, (22209/200000)⟩⟩, ⟨.polynomial 19, [91, 97, 76, 7, 27, 100, 56], ⟨57, true, (29557/200000)⟩⟩, ⟨.polynomial 58, [76, 95, 4, 101, 75, 49, 36], ⟨489, true, (73767/500000)⟩⟩, ⟨.polynomial 21, [26, 92, 99, 93, 102, 29, 70], ⟨147, true, (3312/15625)⟩⟩, ⟨.polynomial 59, [104, 92, 42, 107, 102, 31, 58], ⟨46, true, (11247/100000)⟩⟩, ⟨.polynomial 23, [103, 23, 99, 85, 49, 83, 69], ⟨569, true, (167437/1000000)⟩⟩]
def state11 : List Endpoint := [⟨569, true, (167437/1000000)⟩, ⟨46, true, (11247/100000)⟩, ⟨147, true, (3312/15625)⟩, ⟨489, true, (73767/500000)⟩, ⟨57, true, (29557/200000)⟩, ⟨267, true, (22209/200000)⟩, ⟨236, true, (174139/1000000)⟩, ⟨679, true, (19943/200000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 24, [101, 16, 75, 34, 20, 82, 51], ⟨78, true, (39597/250000)⟩⟩, ⟨.polynomial 60, [11, 106, 51, 39, 35, 44, 72], ⟨479, true, (166987/1000000)⟩⟩, ⟨.polynomial 26, [19, 9, 18, 103, 36, 77, 65], ⟨367, true, (302/3125)⟩⟩, ⟨.polynomial 27, [22, 78, 91, 8, 100, 44, 61], ⟨248, true, (141769/1000000)⟩⟩, ⟨.polynomial 61, [16, 8, 99], ⟨25, true, (381287/1000000)⟩⟩, ⟨.polynomial 31, [26, 74, 105], ⟨369, false, (563651/1000000)⟩⟩, ⟨.polynomial 33, [110, 109, 19], ⟨15, true, (365669/1000000)⟩⟩, ⟨.polynomial 34, [111, 107, 7], ⟨59, true, (353437/1000000)⟩⟩]
def state12 : List Endpoint := [⟨59, true, (353437/1000000)⟩, ⟨15, true, (365669/1000000)⟩, ⟨369, false, (563651/1000000)⟩, ⟨25, true, (381287/1000000)⟩, ⟨248, true, (141769/1000000)⟩, ⟨367, true, (302/3125)⟩, ⟨479, true, (166987/1000000)⟩, ⟨78, true, (39597/250000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨59, true, (353437/1000000)⟩, ⟨15, true, (365669/1000000)⟩, ⟨369, false, (563651/1000000)⟩, ⟨25, true, (381287/1000000)⟩, ⟨248, true, (141769/1000000)⟩, ⟨367, true, (302/3125)⟩, ⟨479, true, (166987/1000000)⟩, ⟨78, true, (39597/250000)⟩, ⟨569, true, (167437/1000000)⟩, ⟨46, true, (11247/100000)⟩, ⟨147, true, (3312/15625)⟩, ⟨489, true, (73767/500000)⟩, ⟨57, true, (29557/200000)⟩, ⟨267, true, (22209/200000)⟩, ⟨236, true, (174139/1000000)⟩, ⟨679, true, (19943/200000)⟩, ⟨589, true, (125983/1000000)⟩, ⟨27, true, (70251/500000)⟩, ⟨156, true, (179669/1000000)⟩, ⟨149, true, (14967/125000)⟩, ⟨389, true, (109097/1000000)⟩, ⟨38, true, (99251/1000000)⟩, ⟨247, true, (13209/100000)⟩, ⟨234, true, (128411/1000000)⟩, ⟨36, true, (172611/1000000)⟩, ⟨568, true, (345947/1000000)⟩, ⟨468, true, (333859/1000000)⟩, ⟨239, true, (159201/500000)⟩, ⟨34, true, (111543/250000)⟩, ⟨125, true, (724231/1000000)⟩, ⟨124, true, (71011/100000)⟩, ⟨39, true, (173823/250000)⟩, ⟨37, true, (201631/1000000)⟩, ⟨567, true, (124381/1000000)⟩, ⟨456, true, (130661/1000000)⟩, ⟨367, false, (57353/250000)⟩, ⟨128, false, (26152696417/31500500000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (26405392173/31500500000)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (52244304203/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010428613/31500500000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (32144831328029/125500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (5490071387/31500500000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 20, 21, 22, 24, 25, 26, 27, 29, 30, 31, 33, 38, 40, 41, 42, 43, 50, 52, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 62, [76, 75, 15], ⟨79, true, (57143/200000)⟩⟩, ⟨.polynomial 35, [15, 71, 62], ⟨123, true, (360139/1000000)⟩⟩, ⟨.polynomial 37, [24, 69, 8], ⟨249, true, (392077/1000000)⟩⟩, ⟨.polynomial 38, [40, 73, 21], ⟨256, false, (566661/1000000)⟩⟩, ⟨.polynomial 63, [75, 17, 37], ⟨256, true, (164213/500000)⟩⟩, ⟨.polynomial 64, [75, 18, 59], ⟨127, true, (59409/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,1, false⟩, [57, 28, 86, 23, 7, 35, 64], ⟨157, true, (250831/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,6, false⟩, [58, 29, 87, 24, 86, 2, 41], ⟨567, true, (331/2500)⟩⟩]
def state13 : List Endpoint := [⟨567, true, (331/2500)⟩, ⟨157, true, (250831/1000000)⟩, ⟨127, true, (59409/200000)⟩, ⟨256, true, (164213/500000)⟩, ⟨256, false, (566661/1000000)⟩, ⟨249, true, (392077/1000000)⟩, ⟨123, true, (360139/1000000)⟩, ⟨79, true, (57143/200000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [58, 79, 20, 25, 36, 31, 74], ⟨347, true, (84023/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [55, 68, 8, 41, 90, 75, 65], ⟨457, true, (56313/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 8,9, false⟩, [56, 69, 9, 42, 84, 30], ⟨789, true, (115419/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [54, 29, 89, 90, 91, 1, 21], ⟨467, true, (112529/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,2, false⟩, [53, 20, 87, 91, 15, 95], ⟨26, true, (93041/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 8,9, true⟩, [54, 21, 88, 92, 53, 29], ⟨689, false, (305863/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 0,2, false⟩, [51, 7, 8, 85, 17, 98], ⟨27, true, (36311/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 0,5, false⟩, [52, 8, 9, 86, 65, 16], ⟨57, false, (328833/1000000)⟩⟩]
def state14 : List Endpoint := [⟨57, false, (328833/1000000)⟩, ⟨27, true, (36311/250000)⟩, ⟨689, false, (305863/500000)⟩, ⟨26, true, (93041/1000000)⟩, ⟨467, true, (112529/1000000)⟩, ⟨789, true, (115419/1000000)⟩, ⟨457, true, (56313/500000)⟩, ⟨347, true, (84023/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 2,1, false⟩, [53, 9, 10, 87, 53], ⟨127, false, (495499/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 5,1, true⟩, [54, 10, 11, 88, 54], ⟨157, false, (89857/200000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 4,8, true⟩, [14, 10, 31, 89, 22, 75, 44], ⟨478, true, (35981/250000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 1,9, true⟩, [15, 11, 32, 90, 88, 74, 72], ⟨179, true, (68229/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,1, false⟩, [3, 74, 33, 90, 50, 30], ⟨146, true, (21633/125000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,9, false⟩, [4, 75, 34, 91, 18, 40, 27], ⟨469, true, (4493/25000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 5,8, true⟩, [24, 37, 81, 27, 84, 47, 38], ⟨578, true, (14039/100000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,3, false⟩, [9, 12, 38, 75, 47, 44, 54], ⟨37, true, (203707/1000000)⟩⟩]
def state15 : List Endpoint := [⟨37, true, (203707/1000000)⟩, ⟨578, true, (14039/100000)⟩, ⟨469, true, (4493/25000)⟩, ⟨146, true, (21633/125000)⟩, ⟨179, true, (68229/500000)⟩, ⟨478, true, (35981/250000)⟩, ⟨157, false, (89857/200000)⟩, ⟨127, false, (495499/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(6,8,9), 7, 2,3, false⟩, [10, 13, 39, 76, 38, 97, 51], ⟨237, true, (8911/62500)⟩⟩, ⟨.polynomial 0, [101, 30], ⟨39, true, (69649/100000)⟩⟩, ⟨.polynomial 42, [14, 80], ⟨124, true, (712379/1000000)⟩⟩, ⟨.polynomial 1, [19, 81], ⟨125, true, (2929/4000)⟩⟩, ⟨.polynomial 43, [13, 40, 99], ⟨25, true, (386029/1000000)⟩⟩, ⟨.polynomial 65, [16, 104, 97], ⟨29, true, (279041/1000000)⟩⟩, ⟨.polynomial 44, [6, 110, 21], ⟨34, true, (464753/1000000)⟩⟩, ⟨.polynomial 45, [40, 109, 10], ⟨14, true, (189267/500000)⟩⟩]
def state16 : List Endpoint := [⟨14, true, (189267/500000)⟩, ⟨34, true, (464753/1000000)⟩, ⟨29, true, (279041/1000000)⟩, ⟨25, true, (386029/1000000)⟩, ⟨125, true, (2929/4000)⟩, ⟨124, true, (712379/1000000)⟩, ⟨39, true, (69649/100000)⟩, ⟨237, true, (8911/62500)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨14, true, (189267/500000)⟩, ⟨34, true, (464753/1000000)⟩, ⟨29, true, (279041/1000000)⟩, ⟨25, true, (386029/1000000)⟩, ⟨125, true, (2929/4000)⟩, ⟨124, true, (712379/1000000)⟩, ⟨39, true, (69649/100000)⟩, ⟨237, true, (8911/62500)⟩, ⟨37, true, (203707/1000000)⟩, ⟨578, true, (14039/100000)⟩, ⟨469, true, (4493/25000)⟩, ⟨179, true, (68229/500000)⟩, ⟨478, true, (35981/250000)⟩, ⟨157, false, (89857/200000)⟩, ⟨127, false, (495499/1000000)⟩, ⟨57, false, (328833/1000000)⟩, ⟨467, true, (112529/1000000)⟩, ⟨789, true, (115419/1000000)⟩, ⟨457, true, (56313/500000)⟩, ⟨347, true, (84023/500000)⟩, ⟨567, true, (331/2500)⟩, ⟨157, true, (250831/1000000)⟩, ⟨127, true, (59409/200000)⟩, ⟨123, true, (360139/1000000)⟩, ⟨79, true, (57143/200000)⟩, ⟨59, true, (353437/1000000)⟩, ⟨369, false, (563651/1000000)⟩, ⟨248, true, (141769/1000000)⟩, ⟨78, true, (39597/250000)⟩, ⟨46, true, (11247/100000)⟩, ⟨489, true, (73767/500000)⟩, ⟨57, true, (29557/200000)⟩, ⟨679, true, (19943/200000)⟩, ⟨389, true, (109097/1000000)⟩, ⟨456, true, (130661/1000000)⟩, ⟨367, false, (57353/250000)⟩, ⟨128, false, (26152696417/31500500000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (26405392173/31500500000)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (52244304203/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010428613/31500500000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (32144831328029/125500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (5490071387/31500500000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 20, 21, 22, 23, 24, 25, 26, 30, 31, 32, 34, 36, 39, 41, 43, 44, 47, 52, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 116, 117] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 47, [29, 75, 10], ⟨49, true, (38519/100000)⟩⟩, ⟨.polynomial 48, [32, 29, 10], ⟨58, true, (446563/1000000)⟩⟩, ⟨.polynomial 49, [9, 69, 61], ⟨239, true, (5134/15625)⟩⟩, ⟨.polynomial 50, [63, 62, 14], ⟨139, true, (161229/500000)⟩⟩, ⟨.polynomial 51, [20, 16, 56], ⟨468, true, (349453/1000000)⟩⟩, ⟨.polynomial 52, [25, 14, 57], ⟨568, true, (36579/100000)⟩⟩, ⟨.polynomial 66, [58, 38, 23], ⟨689, true, (154067/500000)⟩⟩, ⟨.polynomial 67, [10, 82, 9, 86, 48], ⟨26, true, (18743/200000)⟩⟩]
def state17 : List Endpoint := [⟨26, true, (18743/200000)⟩, ⟨689, true, (154067/500000)⟩, ⟨568, true, (36579/100000)⟩, ⟨468, true, (349453/1000000)⟩, ⟨139, true, (161229/500000)⟩, ⟨239, true, (5134/15625)⟩, ⟨58, true, (446563/1000000)⟩, ⟨49, true, (38519/100000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 4, [90, 83, 14, 87, 49], ⟨36, true, (172779/1000000)⟩⟩, ⟨.polynomial 5, [88, 83, 7, 84, 50], ⟨68, true, (80359/500000)⟩⟩, ⟨.polynomial 6, [33, 37, 83, 15, 46], ⟨234, true, (28259/200000)⟩⟩, ⟨.polynomial 7, [83, 33, 16, 82, 48], ⟨247, true, (27159/200000)⟩⟩, ⟨.polynomial 8, [96, 45, 18, 85, 51], ⟨38, true, (12437/125000)⟩⟩, ⟨.polynomial 9, [0, 77, 19, 78, 62], ⟨389, true, (27327/250000)⟩⟩, ⟨.polynomial 12, [19, 69, 83, 72, 51], ⟨149, true, (119987/1000000)⟩⟩, ⟨.polynomial 54, [19, 69, 85, 36, 29], ⟨156, true, (92257/500000)⟩⟩]
def state18 : List Endpoint := [⟨156, true, (92257/500000)⟩, ⟨149, true, (119987/1000000)⟩, ⟨389, true, (27327/250000)⟩, ⟨38, true, (12437/125000)⟩, ⟨247, true, (27159/200000)⟩, ⟨234, true, (28259/200000)⟩, ⟨68, true, (80359/500000)⟩, ⟨36, true, (172779/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 68, [47, 38, 93, 87, 29], ⟨27, true, (155459/1000000)⟩⟩, ⟨.polynomial 55, [23, 73, 42, 81, 61], ⟨359, true, (185267/1000000)⟩⟩, ⟨.polynomial 15, [42, 4, 92, 77, 64], ⟨789, true, (115491/1000000)⟩⟩, ⟨.polynomial 16, [44, 49, 93, 75, 63], ⟨589, true, (139201/1000000)⟩⟩, ⟨.polynomial 56, [72, 19, 1, 49, 13, 100, 65], ⟨679, true, (102881/1000000)⟩⟩, ⟨.polynomial 17, [44, 100, 82, 24, 91, 103, 64], ⟨236, true, (8989/50000)⟩⟩, ⟨.polynomial 57, [92, 53, 76, 25, 44, 101, 65], ⟨267, true, (117077/1000000)⟩⟩, ⟨.polynomial 19, [95, 100, 81, 6, 27, 103, 61], ⟨57, true, (18843/125000)⟩⟩]
def state19 : List Endpoint := [⟨57, true, (18843/125000)⟩, ⟨267, true, (117077/1000000)⟩, ⟨236, true, (8989/50000)⟩, ⟨679, true, (102881/1000000)⟩, ⟨589, true, (139201/1000000)⟩, ⟨789, true, (115491/1000000)⟩, ⟨359, true, (185267/1000000)⟩, ⟨27, true, (155459/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 58, [81, 48, 4, 104, 80, 52, 39], ⟨489, true, (164969/1000000)⟩⟩, ⟨.polynomial 21, [25, 96, 102, 97, 105, 29, 75], ⟨147, true, (214681/1000000)⟩⟩, ⟨.polynomial 59, [107, 96, 60, 109, 105, 31, 63], ⟨46, true, (56361/500000)⟩⟩, ⟨.polynomial 23, [106, 23, 102, 90, 52, 88, 74], ⟨569, true, (169877/1000000)⟩⟩, ⟨.polynomial 24, [104, 14, 80, 34, 18, 87, 54], ⟨78, true, (15947/100000)⟩⟩, ⟨.polynomial 60, [11, 109, 54, 48, 35, 47, 77], ⟨479, true, (44229/250000)⟩⟩, ⟨.polynomial 26, [17, 9, 16, 106, 36, 82, 70], ⟨367, true, (97177/1000000)⟩⟩, ⟨.polynomial 27, [20, 83, 96, 8, 104, 47, 66], ⟨248, true, (150357/1000000)⟩⟩]
def state20 : List Endpoint := [⟨248, true, (150357/1000000)⟩, ⟨367, true, (97177/1000000)⟩, ⟨479, true, (44229/250000)⟩, ⟨78, true, (15947/100000)⟩, ⟨569, true, (169877/1000000)⟩, ⟨46, true, (56361/500000)⟩, ⟨147, true, (214681/1000000)⟩, ⟨489, true, (164969/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨248, true, (150357/1000000)⟩, ⟨367, true, (97177/1000000)⟩, ⟨479, true, (44229/250000)⟩, ⟨78, true, (15947/100000)⟩, ⟨569, true, (169877/1000000)⟩, ⟨46, true, (56361/500000)⟩, ⟨147, true, (214681/1000000)⟩, ⟨489, true, (164969/1000000)⟩, ⟨57, true, (18843/125000)⟩, ⟨267, true, (117077/1000000)⟩, ⟨236, true, (8989/50000)⟩, ⟨679, true, (102881/1000000)⟩, ⟨589, true, (139201/1000000)⟩, ⟨27, true, (155459/1000000)⟩, ⟨156, true, (92257/500000)⟩, ⟨149, true, (119987/1000000)⟩, ⟨389, true, (27327/250000)⟩, ⟨38, true, (12437/125000)⟩, ⟨247, true, (27159/200000)⟩, ⟨234, true, (28259/200000)⟩, ⟨36, true, (172779/1000000)⟩, ⟨26, true, (18743/200000)⟩, ⟨568, true, (36579/100000)⟩, ⟨468, true, (349453/1000000)⟩, ⟨239, true, (5134/15625)⟩, ⟨34, true, (464753/1000000)⟩, ⟨125, true, (2929/4000)⟩, ⟨124, true, (712379/1000000)⟩, ⟨39, true, (69649/100000)⟩, ⟨37, true, (203707/1000000)⟩, ⟨567, true, (331/2500)⟩, ⟨456, true, (130661/1000000)⟩, ⟨367, false, (57353/250000)⟩, ⟨128, false, (26152696417/31500500000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (26405392173/31500500000)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (52244304203/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010428613/31500500000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (32144831328029/125500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (5490071387/31500500000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 19, 20, 21, 23, 24, 26, 27, 29, 33, 36, 37, 38, 40, 52, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 61, [13, 8, 68], ⟨25, true, (399203/1000000)⟩⟩, ⟨.polynomial 69, [22, 73, 66], ⟨29, true, (55943/200000)⟩⟩, ⟨.polynomial 31, [22, 45, 74], ⟨369, false, (563483/1000000)⟩⟩, ⟨.polynomial 33, [79, 78, 17], ⟨15, true, (185257/500000)⟩⟩, ⟨.polynomial 34, [80, 76, 8], ⟨59, true, (355877/1000000)⟩⟩, ⟨.polynomial 62, [78, 77, 16], ⟨79, true, (288881/1000000)⟩⟩, ⟨.polynomial 35, [16, 73, 64], ⟨123, true, (18289/50000)⟩⟩, ⟨.polynomial 37, [25, 71, 9], ⟨249, true, (405711/1000000)⟩⟩]
def state21 : List Endpoint := [⟨249, true, (405711/1000000)⟩, ⟨123, true, (18289/50000)⟩, ⟨79, true, (288881/1000000)⟩, ⟨59, true, (355877/1000000)⟩, ⟨15, true, (185257/500000)⟩, ⟨369, false, (563483/1000000)⟩, ⟨29, true, (55943/200000)⟩, ⟨25, true, (399203/1000000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 38, [42, 75, 22], ⟨256, false, (70227/125000)⟩⟩, ⟨.polynomial 63, [77, 18, 39], ⟨256, true, (342477/1000000)⟩⟩, ⟨.polynomial 64, [77, 19, 61], ⟨127, true, (303077/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,1, false⟩, [59, 29, 88, 24, 7, 37, 66], ⟨157, true, (127083/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,6, false⟩, [60, 30, 89, 25, 88, 2, 43], ⟨567, true, (13511/100000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [60, 81, 21, 26, 38, 32, 76], ⟨347, true, (86693/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [57, 70, 8, 43, 92, 77, 67], ⟨457, true, (112743/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 8,9, false⟩, [58, 71, 9, 44, 86, 31], ⟨789, true, (115909/1000000)⟩⟩]
def state22 : List Endpoint := [⟨789, true, (115909/1000000)⟩, ⟨457, true, (112743/1000000)⟩, ⟨347, true, (86693/500000)⟩, ⟨567, true, (13511/100000)⟩, ⟨157, true, (127083/500000)⟩, ⟨127, true, (303077/1000000)⟩, ⟨256, true, (342477/1000000)⟩, ⟨256, false, (70227/125000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [56, 30, 91, 92, 93, 1, 22], ⟨467, true, (3529/31250)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,2, false⟩, [55, 21, 89, 93, 16, 15], ⟨26, true, (95667/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 8,9, true⟩, [56, 22, 90, 94, 55, 30], ⟨689, false, (76233/125000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 0,5, false⟩, [53, 7, 8, 87, 66, 15], ⟨57, false, (161669/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,1, false⟩, [54, 8, 9, 88, 54], ⟨127, false, (123041/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 5,1, true⟩, [55, 9, 10, 89, 55], ⟨157, false, (443253/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 4,8, true⟩, [13, 9, 31, 90, 22, 76, 45], ⟨478, true, (29849/200000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 1,9, true⟩, [14, 10, 32, 91, 89, 75, 73], ⟨179, true, (13773/100000)⟩⟩]
def state23 : List Endpoint := [⟨179, true, (13773/100000)⟩, ⟨478, true, (29849/200000)⟩, ⟨157, false, (443253/1000000)⟩, ⟨127, false, (123041/250000)⟩, ⟨57, false, (161669/500000)⟩, ⟨689, false, (76233/125000)⟩, ⟨26, true, (95667/1000000)⟩, ⟨467, true, (3529/31250)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 4,1, false⟩, [3, 75, 33, 91, 51, 30], ⟨146, true, (87589/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,9, false⟩, [4, 76, 34, 92, 17, 40, 27], ⟨469, true, (36947/200000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 5,8, true⟩, [23, 37, 82, 27, 85, 48, 38], ⟨578, true, (14599/100000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,3, false⟩, [8, 11, 38, 76, 47, 44, 55], ⟨37, true, (204461/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,3, false⟩, [9, 12, 39, 77, 38, 98, 52], ⟨237, true, (18177/125000)⟩⟩, ⟨.polynomial 0, [102, 30], ⟨39, true, (697027/1000000)⟩⟩, ⟨.polynomial 42, [13, 81], ⟨124, true, (356389/500000)⟩⟩, ⟨.polynomial 1, [18, 82], ⟨125, true, (9187/12500)⟩⟩]
def state24 : List Endpoint := [⟨125, true, (9187/12500)⟩, ⟨124, true, (356389/500000)⟩, ⟨39, true, (697027/1000000)⟩, ⟨237, true, (18177/125000)⟩, ⟨37, true, (204461/1000000)⟩, ⟨578, true, (14599/100000)⟩, ⟨469, true, (36947/200000)⟩, ⟨146, true, (87589/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 65, [14, 104, 97], ⟨29, true, (281667/1000000)⟩⟩, ⟨.polynomial 44, [5, 110, 19], ⟨34, true, (470847/1000000)⟩⟩, ⟨.polynomial 45, [39, 109, 9], ⟨14, true, (3809/10000)⟩⟩, ⟨.polynomial 47, [40, 107, 9], ⟨49, true, (390457/1000000)⟩⟩, ⟨.polynomial 48, [44, 39, 9], ⟨58, true, (114051/250000)⟩⟩, ⟨.polynomial 49, [8, 101, 93], ⟨239, true, (41427/125000)⟩⟩, ⟨.polynomial 50, [95, 94, 14], ⟨139, true, (32373/100000)⟩⟩, ⟨.polynomial 51, [22, 16, 88], ⟨468, true, (355173/1000000)⟩⟩]
def state25 : List Endpoint := [⟨468, true, (355173/1000000)⟩, ⟨139, true, (32373/100000)⟩, ⟨239, true, (41427/125000)⟩, ⟨58, true, (114051/250000)⟩, ⟨49, true, (390457/1000000)⟩, ⟨14, true, (3809/10000)⟩, ⟨34, true, (470847/1000000)⟩, ⟨29, true, (281667/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨468, true, (355173/1000000)⟩, ⟨139, true, (32373/100000)⟩, ⟨239, true, (41427/125000)⟩, ⟨58, true, (114051/250000)⟩, ⟨49, true, (390457/1000000)⟩, ⟨14, true, (3809/10000)⟩, ⟨34, true, (470847/1000000)⟩, ⟨29, true, (281667/1000000)⟩, ⟨125, true, (9187/12500)⟩, ⟨124, true, (356389/500000)⟩, ⟨39, true, (697027/1000000)⟩, ⟨37, true, (204461/1000000)⟩, ⟨578, true, (14599/100000)⟩, ⟨157, false, (443253/1000000)⟩, ⟨127, false, (123041/250000)⟩, ⟨57, false, (161669/500000)⟩, ⟨467, true, (3529/31250)⟩, ⟨789, true, (115909/1000000)⟩, ⟨457, true, (112743/1000000)⟩, ⟨347, true, (86693/500000)⟩, ⟨567, true, (13511/100000)⟩, ⟨157, true, (127083/500000)⟩, ⟨127, true, (303077/1000000)⟩, ⟨123, true, (18289/50000)⟩, ⟨79, true, (288881/1000000)⟩, ⟨59, true, (355877/1000000)⟩, ⟨369, false, (563483/1000000)⟩, ⟨25, true, (399203/1000000)⟩, ⟨248, true, (150357/1000000)⟩, ⟨78, true, (15947/100000)⟩, ⟨46, true, (56361/500000)⟩, ⟨489, true, (164969/1000000)⟩, ⟨57, true, (18843/125000)⟩, ⟨679, true, (102881/1000000)⟩, ⟨389, true, (27327/250000)⟩, ⟨456, true, (130661/1000000)⟩, ⟨367, false, (57353/250000)⟩, ⟨128, false, (26152696417/31500500000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (26405392173/31500500000)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (52244304203/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010428613/31500500000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (32144831328029/125500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (5490071387/31500500000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 18, 19, 20, 23, 24, 25, 26, 27, 28, 29, 33, 34, 35, 37, 39, 40, 43, 45, 47, 48, 51, 56, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 52, [20, 12, 53], ⟨568, true, (3741/10000)⟩⟩, ⟨.polynomial 66, [54, 34, 18], ⟨689, true, (31179/100000)⟩⟩, ⟨.polynomial 67, [29, 78, 9, 82, 44], ⟨26, true, (47971/500000)⟩⟩, ⟨.polynomial 4, [86, 79, 13, 83, 45], ⟨36, true, (34571/200000)⟩⟩, ⟨.polynomial 5, [84, 79, 7, 80, 46], ⟨68, true, (40519/250000)⟩⟩, ⟨.polynomial 6, [28, 33, 79, 14, 42], ⟨234, true, (73043/500000)⟩⟩, ⟨.polynomial 7, [79, 28, 15, 78, 44], ⟨247, true, (68497/500000)⟩⟩, ⟨.polynomial 8, [92, 41, 17, 81, 47], ⟨38, true, (24897/250000)⟩⟩]
def state26 : List Endpoint := [⟨38, true, (24897/250000)⟩, ⟨247, true, (68497/500000)⟩, ⟨234, true, (73043/500000)⟩, ⟨68, true, (40519/250000)⟩, ⟨36, true, (34571/200000)⟩, ⟨26, true, (47971/500000)⟩, ⟨689, true, (31179/100000)⟩, ⟨568, true, (3741/10000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 9, [0, 73, 18, 74, 58], ⟨389, true, (109397/1000000)⟩⟩, ⟨.polynomial 12, [18, 65, 79, 68, 47], ⟨149, true, (3751/31250)⟩⟩, ⟨.polynomial 54, [18, 65, 81, 31, 24], ⟨156, true, (93453/500000)⟩⟩, ⟨.polynomial 68, [43, 33, 89, 83, 24], ⟨27, true, (161609/1000000)⟩⟩, ⟨.polynomial 55, [22, 69, 37, 77, 57], ⟨359, true, (23259/125000)⟩⟩, ⟨.polynomial 15, [37, 4, 88, 73, 60], ⟨789, true, (5797/50000)⟩⟩, ⟨.polynomial 16, [39, 45, 89, 71, 59], ⟨589, true, (18379/125000)⟩⟩, ⟨.polynomial 56, [68, 19, 1, 45, 13, 96, 61], ⟨679, true, (104089/1000000)⟩⟩]
def state27 : List Endpoint := [⟨679, true, (104089/1000000)⟩, ⟨589, true, (18379/125000)⟩, ⟨789, true, (5797/50000)⟩, ⟨359, true, (23259/125000)⟩, ⟨27, true, (161609/1000000)⟩, ⟨156, true, (93453/500000)⟩, ⟨149, true, (3751/31250)⟩, ⟨389, true, (109397/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 17, [39, 96, 78, 43, 87, 99, 60], ⟨236, true, (182431/1000000)⟩⟩, ⟨.polynomial 57, [88, 49, 72, 44, 39, 97, 61], ⟨267, true, (601/5000)⟩⟩, ⟨.polynomial 19, [91, 96, 77, 6, 26, 99, 57], ⟨57, true, (75949/500000)⟩⟩, ⟨.polynomial 58, [77, 43, 4, 100, 76, 48, 34], ⟨489, true, (85623/500000)⟩⟩, ⟨.polynomial 21, [25, 92, 98, 93, 101, 28, 71], ⟨147, true, (43073/200000)⟩⟩, ⟨.polynomial 59, [103, 92, 56, 105, 101, 30, 59], ⟨46, true, (56383/500000)⟩⟩, ⟨.polynomial 23, [102, 23, 98, 86, 47, 84, 70], ⟨569, true, (213/1250)⟩⟩, ⟨.polynomial 24, [100, 14, 76, 33, 18, 83, 49], ⟨78, true, (31969/200000)⟩⟩]
def state28 : List Endpoint := [⟨78, true, (31969/200000)⟩, ⟨569, true, (213/1250)⟩, ⟨46, true, (56383/500000)⟩, ⟨147, true, (43073/200000)⟩, ⟨489, true, (85623/500000)⟩, ⟨57, true, (75949/500000)⟩, ⟨267, true, (601/5000)⟩, ⟨236, true, (182431/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 60, [11, 105, 49, 43, 34, 42, 73], ⟨479, true, (899/5000)⟩⟩, ⟨.polynomial 26, [17, 9, 16, 102, 35, 78, 66], ⟨367, true, (97391/1000000)⟩⟩, ⟨.polynomial 27, [20, 79, 92, 8, 100, 42, 62], ⟨248, true, (153727/1000000)⟩⟩, ⟨.polynomial 61, [15, 8, 99], ⟨25, true, (406507/1000000)⟩⟩, ⟨.polynomial 69, [25, 104, 97], ⟨29, true, (140971/500000)⟩⟩, ⟨.polynomial 31, [25, 76, 105], ⟨369, false, (563407/1000000)⟩⟩, ⟨.polynomial 33, [110, 109, 19], ⟨15, true, (186453/500000)⟩⟩, ⟨.polynomial 34, [111, 107, 8], ⟨59, true, (891/2500)⟩⟩]
def state29 : List Endpoint := [⟨59, true, (891/2500)⟩, ⟨15, true, (186453/500000)⟩, ⟨369, false, (563407/1000000)⟩, ⟨29, true, (140971/500000)⟩, ⟨25, true, (406507/1000000)⟩, ⟨248, true, (153727/1000000)⟩, ⟨367, true, (97391/1000000)⟩, ⟨479, true, (899/5000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨59, true, (891/2500)⟩, ⟨15, true, (186453/500000)⟩, ⟨369, false, (563407/1000000)⟩, ⟨29, true, (140971/500000)⟩, ⟨25, true, (406507/1000000)⟩, ⟨248, true, (153727/1000000)⟩, ⟨367, true, (97391/1000000)⟩, ⟨479, true, (899/5000)⟩, ⟨78, true, (31969/200000)⟩, ⟨569, true, (213/1250)⟩, ⟨46, true, (56383/500000)⟩, ⟨147, true, (43073/200000)⟩, ⟨489, true, (85623/500000)⟩, ⟨57, true, (75949/500000)⟩, ⟨267, true, (601/5000)⟩, ⟨236, true, (182431/1000000)⟩, ⟨679, true, (104089/1000000)⟩, ⟨589, true, (18379/125000)⟩, ⟨27, true, (161609/1000000)⟩, ⟨156, true, (93453/500000)⟩, ⟨149, true, (3751/31250)⟩, ⟨389, true, (109397/1000000)⟩, ⟨38, true, (24897/250000)⟩, ⟨247, true, (68497/500000)⟩, ⟨234, true, (73043/500000)⟩, ⟨36, true, (34571/200000)⟩, ⟨568, true, (3741/10000)⟩, ⟨468, true, (355173/1000000)⟩, ⟨239, true, (41427/125000)⟩, ⟨34, true, (470847/1000000)⟩, ⟨125, true, (9187/12500)⟩, ⟨124, true, (356389/500000)⟩, ⟨39, true, (697027/1000000)⟩, ⟨37, true, (204461/1000000)⟩, ⟨567, true, (13511/100000)⟩, ⟨456, true, (130661/1000000)⟩, ⟨367, false, (57353/250000)⟩, ⟨128, false, (26152696417/31500500000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (26405392173/31500500000)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (52244304203/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (26010428613/31500500000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (32144831328029/125500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (5490071387/31500500000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 22, 23, 24, 25, 26, 28, 31, 32, 34, 38, 40, 41, 42, 43, 52, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 62, [76, 75, 16], ⟨79, true, (290089/1000000)⟩⟩, ⟨.polynomial 35, [16, 71, 62], ⟨123, true, (368431/1000000)⟩⟩, ⟨.polynomial 37, [25, 69, 9], ⟨249, true, (204897/500000)⟩⟩, ⟨.polynomial 38, [41, 73, 22], ⟨256, false, (8741/15625)⟩⟩, ⟨.polynomial 63, [75, 18, 38], ⟨256, true, (34831/100000)⟩⟩, ⟨.polynomial 64, [75, 19, 59], ⟨127, true, (1531/5000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,1, false⟩, [57, 29, 86, 24, 7, 36, 64], ⟨157, true, (51087/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,6, false⟩, [58, 30, 87, 25, 86, 2, 42], ⟨567, true, (17029/125000)⟩⟩]
def state30 : List Endpoint := [⟨567, true, (17029/125000)⟩, ⟨157, true, (51087/200000)⟩, ⟨127, true, (1531/5000)⟩, ⟨256, true, (34831/100000)⟩, ⟨256, false, (8741/15625)⟩, ⟨249, true, (204897/500000)⟩, ⟨123, true, (368431/1000000)⟩, ⟨79, true, (290089/1000000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [58, 79, 21, 26, 37, 32, 74], ⟨347, true, (43823/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [56, 68, 8, 42, 90, 75, 65], ⟨457, true, (112787/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 8,9, false⟩, [57, 69, 9, 43, 84, 31], ⟨789, true, (116099/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [55, 30, 89, 90, 91, 1, 22], ⟨467, true, (11303/100000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,2, false⟩, [54, 21, 87, 91, 16, 15], ⟨26, true, (9701/100000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 8,9, true⟩, [55, 22, 88, 92, 54, 30], ⟨689, false, (15219/25000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 0,5, false⟩, [52, 7, 8, 85, 64, 15], ⟨57, false, (64101/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,1, false⟩, [53, 8, 9, 86, 53], ⟨127, false, (98179/200000)⟩⟩]
def state31 : List Endpoint := [⟨127, false, (98179/200000)⟩, ⟨57, false, (64101/200000)⟩, ⟨689, false, (15219/25000)⟩, ⟨26, true, (9701/100000)⟩, ⟨467, true, (11303/100000)⟩, ⟨789, true, (116099/1000000)⟩, ⟨457, true, (112787/1000000)⟩, ⟨347, true, (43823/250000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 5,1, true⟩, [54, 9, 10, 87, 54], ⟨157, false, (44013/100000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 4,8, true⟩, [13, 9, 31, 88, 22, 74, 44], ⟨478, true, (37843/250000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 1,9, true⟩, [14, 10, 32, 89, 87, 73, 71], ⟨179, true, (27659/200000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,1, false⟩, [3, 73, 33, 89, 50, 30], ⟨146, true, (43959/250000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,9, false⟩, [4, 74, 34, 90, 17, 40, 27], ⟨469, true, (149/800)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 5,8, true⟩, [23, 37, 80, 27, 83, 47, 38], ⟨578, true, (7437/50000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,3, false⟩, [8, 11, 38, 74, 47, 44, 54], ⟨37, true, (204831/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,3, false⟩, [9, 12, 39, 75, 38, 96, 51], ⟨237, true, (73239/500000)⟩⟩]
def state32 : List Endpoint := [⟨237, true, (73239/500000)⟩, ⟨37, true, (204831/1000000)⟩, ⟨578, true, (7437/50000)⟩, ⟨469, true, (149/800)⟩, ⟨146, true, (43959/250000)⟩, ⟨179, true, (27659/200000)⟩, ⟨478, true, (37843/250000)⟩, ⟨157, false, (44013/100000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 0, [100, 30], ⟨39, true, (697241/1000000)⟩⟩, ⟨.polynomial 42, [13, 79], ⟨124, true, (8911/12500)⟩⟩, ⟨.polynomial 1, [18, 80], ⟨125, true, (368041/500000)⟩⟩, ⟨.polynomial 65, [14, 102, 95], ⟨29, true, (28301/100000)⟩⟩, ⟨.polynomial 44, [5, 108, 19], ⟨34, true, (473123/1000000)⟩⟩, ⟨.polynomial 45, [39, 107, 9], ⟨14, true, (190801/500000)⟩⟩, ⟨.polynomial 47, [40, 105, 9], ⟨49, true, (24501/62500)⟩⟩, ⟨.polynomial 48, [44, 39, 9], ⟨58, true, (460483/1000000)⟩⟩]
def state33 : List Endpoint := [⟨58, true, (460483/1000000)⟩, ⟨49, true, (24501/62500)⟩, ⟨14, true, (190801/500000)⟩, ⟨34, true, (473123/1000000)⟩, ⟨29, true, (28301/100000)⟩, ⟨125, true, (368041/500000)⟩, ⟨124, true, (8911/12500)⟩, ⟨39, true, (697241/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨58, true, (460483/1000000)⟩, ⟨49, true, (24501/62500)⟩, ⟨14, true, (190801/500000)⟩, ⟨34, true, (473123/1000000)⟩, ⟨29, true, (28301/100000)⟩, ⟨125, true, (368041/500000)⟩, ⟨124, true, (8911/12500)⟩, ⟨39, true, (697241/1000000)⟩, ⟨237, true, (73239/500000)⟩, ⟨37, true, (204831/1000000)⟩, ⟨578, true, (7437/50000)⟩, ⟨179, true, (27659/200000)⟩, ⟨478, true, (37843/250000)⟩, ⟨157, false, (44013/100000)⟩, ⟨127, false, (98179/200000)⟩, ⟨57, false, (64101/200000)⟩, ⟨467, true, (11303/100000)⟩, ⟨789, true, (116099/1000000)⟩, ⟨567, true, (17029/125000)⟩, ⟨157, true, (51087/200000)⟩, ⟨127, true, (1531/5000)⟩, ⟨123, true, (368431/1000000)⟩, ⟨79, true, (290089/1000000)⟩, ⟨59, true, (891/2500)⟩, ⟨369, false, (563407/1000000)⟩, ⟨25, true, (406507/1000000)⟩, ⟨248, true, (153727/1000000)⟩, ⟨78, true, (31969/200000)⟩, ⟨46, true, (56383/500000)⟩, ⟨489, true, (85623/500000)⟩, ⟨57, true, (75949/500000)⟩, ⟨679, true, (104089/1000000)⟩, ⟨389, true, (109397/1000000)⟩, ⟨456, true, (130661/1000000)⟩, ⟨367, false, (57353/250000)⟩, ⟨128, false, (26152696417/31500500000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (26405392173/31500500000)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (52244304203/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (26010428613/31500500000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (32144831328029/125500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (5490071387/31500500000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 20, 21, 24, 25, 26, 30, 31, 32, 34, 36, 37, 40, 42, 44, 45, 48, 53, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 49, [8, 65, 57], ⟨239, true, (166239/500000)⟩⟩, ⟨.polynomial 50, [59, 58, 12], ⟨139, true, (64859/200000)⟩⟩, ⟨.polynomial 51, [18, 14, 52], ⟨468, true, (178701/500000)⟩⟩, ⟨.polynomial 52, [21, 13, 53], ⟨568, true, (94493/250000)⟩⟩, ⟨.polynomial 66, [54, 35, 21], ⟨689, true, (78297/250000)⟩⟩, ⟨.polynomial 67, [30, 78, 9, 82, 45], ⟨26, true, (2429/25000)⟩⟩, ⟨.polynomial 4, [86, 79, 13, 83, 46], ⟨36, true, (34577/200000)⟩⟩, ⟨.polynomial 5, [84, 79, 7, 80, 47], ⟨68, true, (162679/1000000)⟩⟩]
def state34 : List Endpoint := [⟨68, true, (162679/1000000)⟩, ⟨36, true, (34577/200000)⟩, ⟨26, true, (2429/25000)⟩, ⟨689, true, (78297/250000)⟩, ⟨568, true, (94493/250000)⟩, ⟨468, true, (178701/500000)⟩, ⟨139, true, (64859/200000)⟩, ⟨239, true, (166239/500000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 6, [29, 34, 79, 14, 43], ⟨234, true, (148073/1000000)⟩⟩, ⟨.polynomial 7, [79, 29, 15, 78, 45], ⟨247, true, (34401/250000)⟩⟩, ⟨.polynomial 8, [92, 42, 17, 81, 48], ⟨38, true, (49813/500000)⟩⟩, ⟨.polynomial 9, [0, 73, 18, 74, 58], ⟨389, true, (109433/1000000)⟩⟩, ⟨.polynomial 54, [17, 64, 80, 31, 26], ⟨156, true, (93921/500000)⟩⟩, ⟨.polynomial 68, [43, 33, 88, 82, 26], ⟨27, true, (164629/1000000)⟩⟩, ⟨.polynomial 15, [36, 2, 86, 71, 59], ⟨789, true, (7257/62500)⟩⟩, ⟨.polynomial 16, [38, 44, 87, 69, 58], ⟨589, true, (37451/250000)⟩⟩]
def state35 : List Endpoint := [⟨589, true, (37451/250000)⟩, ⟨789, true, (7257/62500)⟩, ⟨27, true, (164629/1000000)⟩, ⟨156, true, (93921/500000)⟩, ⟨389, true, (109433/1000000)⟩, ⟨38, true, (49813/500000)⟩, ⟨247, true, (34401/250000)⟩, ⟨234, true, (148073/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 56, [66, 17, 1, 44, 11, 94, 60], ⟨679, true, (52243/500000)⟩⟩, ⟨.polynomial 17, [38, 94, 76, 42, 85, 97, 59], ⟨236, true, (91917/500000)⟩⟩, ⟨.polynomial 57, [86, 48, 70, 43, 38, 95, 60], ⟨267, true, (15229/125000)⟩⟩, ⟨.polynomial 19, [89, 94, 75, 5, 24, 97, 56], ⟨57, true, (76221/500000)⟩⟩, ⟨.polynomial 58, [75, 42, 4, 98, 74, 47, 35], ⟨489, true, (21753/125000)⟩⟩, ⟨.polynomial 21, [23, 90, 96, 91, 99, 26, 69], ⟨147, true, (215611/1000000)⟩⟩, ⟨.polynomial 59, [101, 90, 55, 103, 99, 28, 58], ⟨46, true, (112777/1000000)⟩⟩, ⟨.polynomial 23, [100, 21, 96, 84, 46, 82, 69], ⟨569, true, (85277/500000)⟩⟩]
def state36 : List Endpoint := [⟨569, true, (85277/500000)⟩, ⟨46, true, (112777/1000000)⟩, ⟨147, true, (215611/1000000)⟩, ⟨489, true, (21753/125000)⟩, ⟨57, true, (76221/500000)⟩, ⟨267, true, (15229/125000)⟩, ⟨236, true, (91917/500000)⟩, ⟨679, true, (52243/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 24, [98, 12, 74, 31, 16, 81, 48], ⟨78, true, (20001/125000)⟩⟩, ⟨.polynomial 26, [14, 8, 13, 99, 32, 75, 64], ⟨367, true, (24367/250000)⟩⟩, ⟨.polynomial 27, [17, 76, 89, 7, 97, 42, 60], ⟨248, true, (31047/200000)⟩⟩, ⟨.polynomial 61, [13, 7, 96], ⟨25, true, (410071/1000000)⟩⟩, ⟨.polynomial 69, [22, 101, 94], ⟨29, true, (7079/25000)⟩⟩, ⟨.polynomial 31, [22, 74, 102], ⟨369, false, (563377/1000000)⟩⟩, ⟨.polynomial 33, [107, 106, 17], ⟨15, true, (186921/500000)⟩⟩, ⟨.polynomial 34, [108, 104, 7], ⟨59, true, (178277/500000)⟩⟩]
def state37 : List Endpoint := [⟨59, true, (178277/500000)⟩, ⟨15, true, (186921/500000)⟩, ⟨369, false, (563377/1000000)⟩, ⟨29, true, (7079/25000)⟩, ⟨25, true, (410071/1000000)⟩, ⟨248, true, (31047/200000)⟩, ⟨367, true, (24367/250000)⟩, ⟨78, true, (20001/125000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨59, true, (178277/500000)⟩, ⟨15, true, (186921/500000)⟩, ⟨369, false, (563377/1000000)⟩, ⟨29, true, (7079/25000)⟩, ⟨25, true, (410071/1000000)⟩, ⟨248, true, (31047/200000)⟩, ⟨367, true, (24367/250000)⟩, ⟨78, true, (20001/125000)⟩, ⟨569, true, (85277/500000)⟩, ⟨46, true, (112777/1000000)⟩, ⟨147, true, (215611/1000000)⟩, ⟨489, true, (21753/125000)⟩, ⟨57, true, (76221/500000)⟩, ⟨267, true, (15229/125000)⟩, ⟨236, true, (91917/500000)⟩, ⟨679, true, (52243/500000)⟩, ⟨589, true, (37451/250000)⟩, ⟨27, true, (164629/1000000)⟩, ⟨156, true, (93921/500000)⟩, ⟨389, true, (109433/1000000)⟩, ⟨38, true, (49813/500000)⟩, ⟨247, true, (34401/250000)⟩, ⟨234, true, (148073/1000000)⟩, ⟨36, true, (34577/200000)⟩, ⟨568, true, (94493/250000)⟩, ⟨468, true, (178701/500000)⟩, ⟨239, true, (166239/500000)⟩, ⟨34, true, (473123/1000000)⟩, ⟨125, true, (368041/500000)⟩, ⟨124, true, (8911/12500)⟩, ⟨39, true, (697241/1000000)⟩, ⟨37, true, (204831/1000000)⟩, ⟨567, true, (17029/125000)⟩, ⟨456, true, (130661/1000000)⟩, ⟨367, false, (57353/250000)⟩, ⟨128, false, (26152696417/31500500000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (26405392173/31500500000)⟩, ⟨39, false, (52244304203/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (26010428613/31500500000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (32144831328029/125500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (5490071387/31500500000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 25, 28, 29, 31, 35, 37, 38, 39, 41, 50, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.polynomial 62, [73, 72, 15], ⟨79, true, (145243/500000)⟩⟩, ⟨.polynomial 35, [15, 68, 59], ⟨123, true, (184917/500000)⟩⟩, ⟨.polynomial 38, [38, 69, 20], ⟨256, false, (69811/125000)⟩⟩, ⟨.polynomial 63, [71, 16, 35], ⟨256, true, (43883/125000)⟩⟩, ⟨.polynomial 64, [71, 17, 55], ⟨127, true, (38479/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,1, false⟩, [53, 26, 82, 22, 6, 33, 60], ⟨157, true, (127997/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,6, false⟩, [54, 27, 83, 23, 82, 2, 39], ⟨567, true, (2137/15625)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [54, 75, 19, 24, 34, 29, 70], ⟨347, true, (35211/200000)⟩⟩]
def state38 : List Endpoint := [⟨347, true, (35211/200000)⟩, ⟨567, true, (2137/15625)⟩, ⟨157, true, (127997/500000)⟩, ⟨127, true, (38479/125000)⟩, ⟨256, true, (43883/125000)⟩, ⟨256, false, (69811/125000)⟩, ⟨123, true, (184917/500000)⟩, ⟨79, true, (145243/500000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [52, 64, 7, 39, 86, 71, 61], ⟨457, true, (56401/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 8,9, false⟩, [53, 65, 8, 40, 80, 28], ⟨789, true, (29041/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [52, 28, 85, 86, 87, 1, 20], ⟨467, true, (113067/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,2, false⟩, [51, 19, 83, 87, 15, 14], ⟨26, true, (24421/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 8,9, true⟩, [52, 20, 84, 88, 51, 28], ⟨689, false, (60837/100000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 0,5, false⟩, [49, 7, 8, 81, 60, 14], ⟨57, false, (15953/50000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,1, false⟩, [50, 8, 9, 82, 50], ⟨127, false, (15323/31250)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 5,1, true⟩, [51, 9, 10, 83, 51], ⟨157, false, (219249/500000)⟩⟩]
def state39 : List Endpoint := [⟨157, false, (219249/500000)⟩, ⟨127, false, (15323/31250)⟩, ⟨57, false, (15953/50000)⟩, ⟨689, false, (60837/100000)⟩, ⟨26, true, (24421/250000)⟩, ⟨467, true, (113067/1000000)⟩, ⟨789, true, (29041/250000)⟩, ⟨457, true, (56401/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(2,5,6), 7, 4,8, true⟩, [13, 9, 29, 84, 21, 70, 41], ⟨478, true, (152269/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 1,9, true⟩, [14, 10, 30, 85, 83, 69, 67], ⟨179, true, (138549/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,1, false⟩, [3, 69, 31, 85, 47, 28], ⟨146, true, (176103/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 5,8, true⟩, [21, 34, 75, 25, 78, 43, 35], ⟨578, true, (149869/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,3, false⟩, [7, 10, 35, 69, 43, 40, 50], ⟨37, true, (20497/100000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,3, false⟩, [8, 11, 36, 70, 35, 91, 47], ⟨237, true, (18369/125000)⟩⟩, ⟨.polynomial 0, [95, 28], ⟨39, true, (348659/500000)⟩⟩, ⟨.polynomial 42, [12, 74], ⟨124, true, (712917/1000000)⟩⟩]
def state40 : List Endpoint := [⟨124, true, (712917/1000000)⟩, ⟨39, true, (348659/500000)⟩, ⟨237, true, (18369/125000)⟩, ⟨37, true, (20497/100000)⟩, ⟨578, true, (149869/1000000)⟩, ⟨146, true, (176103/1000000)⟩, ⟨179, true, (138549/1000000)⟩, ⟨478, true, (152269/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 1, [17, 75], ⟨125, true, (368309/500000)⟩⟩, ⟨.polynomial 65, [13, 97, 90], ⟨29, true, (70921/250000)⟩⟩, ⟨.polynomial 44, [5, 103, 18], ⟨34, true, (18961/40000)⟩⟩, ⟨.polynomial 45, [36, 102, 8], ⟨14, true, (9547/25000)⟩⟩, ⟨.polynomial 48, [40, 35, 8], ⟨58, true, (462319/1000000)⟩⟩, ⟨.polynomial 49, [7, 93, 85], ⟨239, true, (41619/125000)⟩⟩, ⟨.polynomial 50, [87, 86, 12], ⟨139, true, (324549/1000000)⟩⟩, ⟨.polynomial 51, [20, 14, 80], ⟨468, true, (5599/15625)⟩⟩]
def state41 : List Endpoint := [⟨468, true, (5599/15625)⟩, ⟨139, true, (324549/1000000)⟩, ⟨239, true, (41619/125000)⟩, ⟨58, true, (462319/1000000)⟩, ⟨14, true, (9547/25000)⟩, ⟨34, true, (18961/40000)⟩, ⟨29, true, (70921/250000)⟩, ⟨125, true, (368309/500000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨468, true, (5599/15625)⟩, ⟨139, true, (324549/1000000)⟩, ⟨239, true, (41619/125000)⟩, ⟨58, true, (462319/1000000)⟩, ⟨14, true, (9547/25000)⟩, ⟨34, true, (18961/40000)⟩, ⟨29, true, (70921/250000)⟩, ⟨125, true, (368309/500000)⟩, ⟨124, true, (712917/1000000)⟩, ⟨39, true, (348659/500000)⟩, ⟨37, true, (20497/100000)⟩, ⟨578, true, (149869/1000000)⟩, ⟨157, false, (219249/500000)⟩, ⟨127, false, (15323/31250)⟩, ⟨57, false, (15953/50000)⟩, ⟨467, true, (113067/1000000)⟩, ⟨789, true, (29041/250000)⟩, ⟨567, true, (2137/15625)⟩, ⟨157, true, (127997/500000)⟩, ⟨127, true, (38479/125000)⟩, ⟨123, true, (184917/500000)⟩, ⟨79, true, (145243/500000)⟩, ⟨59, true, (178277/500000)⟩, ⟨369, false, (563377/1000000)⟩, ⟨25, true, (410071/1000000)⟩, ⟨248, true, (31047/200000)⟩, ⟨78, true, (20001/125000)⟩, ⟨489, true, (21753/125000)⟩, ⟨57, true, (76221/500000)⟩, ⟨679, true, (52243/500000)⟩, ⟨389, true, (109433/1000000)⟩, ⟨456, true, (130661/1000000)⟩, ⟨367, false, (57353/250000)⟩, ⟨128, false, (26152696417/31500500000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (26405392173/31500500000)⟩, ⟨39, false, (52244304203/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (26010428613/31500500000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (32144831328029/125500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (5490071387/31500500000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 16, 17, 18, 21, 22, 25, 26, 27, 30, 31, 32, 34, 36, 37, 39, 43, 44, 47, 51, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.polynomial 52, [17, 11, 47], ⟨568, true, (379637/1000000)⟩⟩, ⟨.polynomial 66, [48, 30, 17], ⟨689, true, (6273/20000)⟩⟩, ⟨.polynomial 67, [26, 72, 8, 76, 40], ⟨26, true, (97757/1000000)⟩⟩, ⟨.polynomial 4, [80, 73, 12, 77, 41], ⟨36, true, (5403/31250)⟩⟩, ⟨.polynomial 5, [78, 73, 7, 74, 42], ⟨68, true, (81469/500000)⟩⟩, ⟨.polynomial 6, [25, 30, 73, 13, 38], ⟨234, true, (149009/1000000)⟩⟩, ⟨.polynomial 7, [73, 25, 14, 72, 40], ⟨247, true, (431/3125)⟩⟩, ⟨.polynomial 8, [86, 37, 16, 75, 43], ⟨38, true, (2491/25000)⟩⟩]
def state42 : List Endpoint := [⟨38, true, (2491/25000)⟩, ⟨247, true, (431/3125)⟩, ⟨234, true, (149009/1000000)⟩, ⟨68, true, (81469/500000)⟩, ⟨36, true, (5403/31250)⟩, ⟨26, true, (97757/1000000)⟩, ⟨689, true, (6273/20000)⟩, ⟨568, true, (379637/1000000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 9, [0, 67, 17, 68, 52], ⟨389, true, (54723/500000)⟩⟩, ⟨.polynomial 54, [16, 58, 74, 27, 22], ⟨156, true, (23533/125000)⟩⟩, ⟨.polynomial 68, [38, 29, 82, 76, 22], ⟨27, true, (41547/250000)⟩⟩, ⟨.polynomial 15, [32, 2, 80, 65, 53], ⟨789, true, (116169/1000000)⟩⟩, ⟨.polynomial 16, [34, 39, 81, 63, 53], ⟨589, true, (151017/1000000)⟩⟩, ⟨.polynomial 17, [33, 87, 69, 37, 78, 90, 53], ⟨236, true, (92267/500000)⟩⟩, ⟨.polynomial 57, [79, 42, 63, 38, 33, 88, 54], ⟨267, true, (122641/1000000)⟩⟩, ⟨.polynomial 70, [62, 37, 3, 89, 13, 43, 54], ⟨679, true, (26177/250000)⟩⟩]
def state43 : List Endpoint := [⟨679, true, (26177/250000)⟩, ⟨267, true, (122641/1000000)⟩, ⟨236, true, (92267/500000)⟩, ⟨589, true, (151017/1000000)⟩, ⟨789, true, (116169/1000000)⟩, ⟨27, true, (41547/250000)⟩, ⟨156, true, (23533/125000)⟩, ⟨389, true, (54723/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 19, [83, 88, 69, 5, 23, 91, 51], ⟨57, true, (152719/1000000)⟩⟩, ⟨.polynomial 58, [69, 38, 4, 92, 68, 43, 31], ⟨489, true, (175329/1000000)⟩⟩, ⟨.polynomial 21, [22, 84, 90, 85, 93, 25, 63], ⟨147, true, (5393/25000)⟩⟩, ⟨.polynomial 59, [95, 84, 50, 97, 93, 27, 53], ⟨46, true, (56391/500000)⟩⟩, ⟨.polynomial 23, [94, 21, 90, 78, 42, 76, 63], ⟨569, true, (170611/1000000)⟩⟩, ⟨.polynomial 24, [92, 12, 68, 30, 16, 75, 44], ⟨78, true, (80037/500000)⟩⟩, ⟨.polynomial 26, [14, 6, 13, 93, 31, 69, 59], ⟨367, true, (3047/31250)⟩⟩, ⟨.polynomial 27, [17, 70, 83, 8, 91, 38, 55], ⟨248, true, (77979/500000)⟩⟩]
def state44 : List Endpoint := [⟨248, true, (77979/500000)⟩, ⟨367, true, (3047/31250)⟩, ⟨78, true, (80037/500000)⟩, ⟨569, true, (170611/1000000)⟩, ⟨46, true, (56391/500000)⟩, ⟨147, true, (5393/25000)⟩, ⟨489, true, (175329/1000000)⟩, ⟨57, true, (152719/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 61, [13, 7, 90], ⟨25, true, (411907/1000000)⟩⟩, ⟨.polynomial 69, [22, 95, 88], ⟨29, true, (283757/1000000)⟩⟩, ⟨.polynomial 31, [22, 68, 96], ⟨369, false, (281683/500000)⟩⟩, ⟨.polynomial 33, [101, 100, 17], ⟨15, true, (46783/125000)⟩⟩, ⟨.polynomial 34, [102, 98, 7], ⟨59, true, (356611/1000000)⟩⟩, ⟨.polynomial 62, [100, 99, 13], ⟨79, true, (72677/250000)⟩⟩, ⟨.polynomial 35, [16, 95, 86], ⟨123, true, (185267/500000)⟩⟩, ⟨.polynomial 38, [65, 96, 21], ⟨256, false, (279033/500000)⟩⟩]
def state45 : List Endpoint := [⟨256, false, (279033/500000)⟩, ⟨123, true, (185267/500000)⟩, ⟨79, true, (72677/250000)⟩, ⟨59, true, (356611/1000000)⟩, ⟨15, true, (46783/125000)⟩, ⟨369, false, (281683/500000)⟩, ⟨29, true, (283757/1000000)⟩, ⟨25, true, (411907/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 63, [98, 17, 49], ⟨256, true, (352409/1000000)⟩⟩, ⟨.polynomial 64, [98, 18, 82], ⟨127, true, (308641/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,1, false⟩, [80, 27, 109, 23, 6, 41, 87], ⟨157, true, (51253/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,6, false⟩, [81, 28, 110, 24, 109, 2, 66], ⟨567, true, (68517/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [81, 102, 19, 25, 41, 30, 97], ⟨347, true, (88197/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [79, 91, 7, 47, 113, 98, 88], ⟨457, true, (11281/100000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 8,9, false⟩, [80, 92, 8, 48, 107, 29], ⟨789, true, (58099/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [79, 29, 112, 113, 114, 1, 20], ⟨467, true, (28271/250000)⟩⟩]
def state46 : List Endpoint := [⟨467, true, (28271/250000)⟩, ⟨789, true, (58099/500000)⟩, ⟨457, true, (11281/100000)⟩, ⟨347, true, (88197/500000)⟩, ⟨567, true, (68517/500000)⟩, ⟨157, true, (51253/200000)⟩, ⟨127, true, (308641/1000000)⟩, ⟨256, true, (352409/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨467, true, (28271/250000)⟩, ⟨789, true, (58099/500000)⟩, ⟨347, true, (88197/500000)⟩, ⟨567, true, (68517/500000)⟩, ⟨157, true, (51253/200000)⟩, ⟨127, true, (308641/1000000)⟩, ⟨256, false, (279033/500000)⟩, ⟨123, true, (185267/500000)⟩, ⟨79, true, (72677/250000)⟩, ⟨59, true, (356611/1000000)⟩, ⟨15, true, (46783/125000)⟩, ⟨369, false, (281683/500000)⟩, ⟨29, true, (283757/1000000)⟩, ⟨25, true, (411907/1000000)⟩, ⟨248, true, (77979/500000)⟩, ⟨367, true, (3047/31250)⟩, ⟨78, true, (80037/500000)⟩, ⟨569, true, (170611/1000000)⟩, ⟨46, true, (56391/500000)⟩, ⟨147, true, (5393/25000)⟩, ⟨489, true, (175329/1000000)⟩, ⟨57, true, (152719/1000000)⟩, ⟨679, true, (26177/250000)⟩, ⟨267, true, (122641/1000000)⟩, ⟨236, true, (92267/500000)⟩, ⟨589, true, (151017/1000000)⟩, ⟨389, true, (54723/500000)⟩, ⟨38, true, (2491/25000)⟩, ⟨36, true, (5403/31250)⟩, ⟨568, true, (379637/1000000)⟩, ⟨468, true, (5599/15625)⟩, ⟨239, true, (41619/125000)⟩, ⟨124, true, (712917/1000000)⟩, ⟨39, true, (348659/500000)⟩, ⟨456, true, (130661/1000000)⟩, ⟨367, false, (57353/250000)⟩, ⟨128, false, (26152696417/31500500000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (26405392173/31500500000)⟩, ⟨39, false, (52244304203/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (26010428613/31500500000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (32144831328029/125500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (5490071387/31500500000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 31, 32, 36, 39, 40, 42, 48, 49, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(0,5,9), 6, 0,2, false⟩, [41, 17, 73, 77, 13, 12], ⟨26, true, (49013/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 8,9, true⟩, [42, 18, 74, 78, 41, 26], ⟨689, false, (608199/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 0,5, false⟩, [39, 6, 7, 71, 50, 12], ⟨57, false, (79587/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,1, false⟩, [40, 7, 8, 72, 40], ⟨127, false, (98013/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 5,1, true⟩, [41, 8, 9, 73, 41], ⟨157, false, (437689/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 4,8, true⟩, [11, 8, 28, 74, 19, 60, 35], ⟨478, true, (38169/250000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 1,9, true⟩, [12, 9, 29, 75, 73, 59, 57], ⟨179, true, (8667/62500)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,1, false⟩, [3, 59, 30, 75, 39, 26], ⟨146, true, (44057/250000)⟩⟩]
def state47 : List Endpoint := [⟨146, true, (44057/250000)⟩, ⟨179, true, (8667/62500)⟩, ⟨478, true, (38169/250000)⟩, ⟨157, false, (437689/1000000)⟩, ⟨127, false, (98013/200000)⟩, ⟨57, false, (79587/250000)⟩, ⟨689, false, (608199/1000000)⟩, ⟨26, true, (49013/500000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(3,9,6), 7, 5,8, true⟩, [19, 30, 65, 23, 68, 37, 33], ⟨578, true, (150359/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,3, false⟩, [7, 10, 31, 59, 37, 36, 42], ⟨37, true, (102513/500000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,3, false⟩, [8, 11, 32, 60, 34, 81, 41], ⟨237, true, (73589/500000)⟩⟩, ⟨.polynomial 0, [85, 26], ⟨39, true, (348677/500000)⟩⟩, ⟨.polynomial 42, [12, 64], ⟨124, true, (356467/500000)⟩⟩, ⟨.polynomial 1, [16, 65], ⟨125, true, (184221/250000)⟩⟩, ⟨.polynomial 65, [13, 87, 80], ⟨29, true, (142013/500000)⟩⟩, ⟨.polynomial 44, [5, 93, 17], ⟨34, true, (23721/50000)⟩⟩]
def state48 : List Endpoint := [⟨34, true, (23721/50000)⟩, ⟨29, true, (142013/500000)⟩, ⟨125, true, (184221/250000)⟩, ⟨124, true, (356467/500000)⟩, ⟨39, true, (348677/500000)⟩, ⟨237, true, (73589/500000)⟩, ⟨37, true, (102513/500000)⟩, ⟨578, true, (150359/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 45, [34, 92, 8], ⟨14, true, (38201/100000)⟩⟩, ⟨.polynomial 48, [38, 33, 8], ⟨58, true, (28947/62500)⟩⟩, ⟨.polynomial 49, [7, 83, 75], ⟨239, true, (166589/500000)⟩⟩, ⟨.polynomial 50, [77, 76, 12], ⟨139, true, (5073/15625)⟩⟩, ⟨.polynomial 51, [20, 14, 70], ⟨468, true, (8969/25000)⟩⟩, ⟨.polynomial 52, [24, 12, 71], ⟨568, true, (380393/1000000)⟩⟩, ⟨.polynomial 66, [72, 44, 23], ⟨689, true, (156953/500000)⟩⟩, ⟨.polynomial 67, [36, 96, 8, 100, 64], ⟨26, true, (6129/62500)⟩⟩]
def state49 : List Endpoint := [⟨26, true, (6129/62500)⟩, ⟨689, true, (156953/500000)⟩, ⟨568, true, (380393/1000000)⟩, ⟨468, true, (8969/25000)⟩, ⟨139, true, (5073/15625)⟩, ⟨239, true, (166589/500000)⟩, ⟨58, true, (28947/62500)⟩, ⟨14, true, (38201/100000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 4, [104, 97, 12, 101, 65], ⟨36, true, (172901/1000000)⟩⟩, ⟨.polynomial 5, [102, 97, 7, 98, 66], ⟨68, true, (32611/200000)⟩⟩, ⟨.polynomial 6, [33, 40, 97, 13, 62], ⟨234, true, (29893/200000)⟩⟩, ⟨.polynomial 7, [97, 32, 14, 96, 64], ⟨247, true, (138077/1000000)⟩⟩, ⟨.polynomial 8, [110, 54, 16, 99, 67], ⟨38, true, (49823/500000)⟩⟩, ⟨.polynomial 9, [0, 91, 17, 92, 76], ⟨389, true, (27363/250000)⟩⟩, ⟨.polynomial 54, [16, 82, 98, 34, 26], ⟨156, true, (18847/100000)⟩⟩, ⟨.polynomial 68, [52, 36, 106, 100, 26], ⟨27, true, (166973/1000000)⟩⟩]
def state50 : List Endpoint := [⟨27, true, (166973/1000000)⟩, ⟨156, true, (18847/100000)⟩, ⟨389, true, (27363/250000)⟩, ⟨38, true, (49823/500000)⟩, ⟨247, true, (138077/1000000)⟩, ⟨234, true, (29893/200000)⟩, ⟨68, true, (32611/200000)⟩, ⟨36, true, (172901/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨27, true, (166973/1000000)⟩, ⟨156, true, (18847/100000)⟩, ⟨389, true, (27363/250000)⟩, ⟨38, true, (49823/500000)⟩, ⟨247, true, (138077/1000000)⟩, ⟨234, true, (29893/200000)⟩, ⟨68, true, (32611/200000)⟩, ⟨36, true, (172901/1000000)⟩, ⟨26, true, (6129/62500)⟩, ⟨689, true, (156953/500000)⟩, ⟨568, true, (380393/1000000)⟩, ⟨468, true, (8969/25000)⟩, ⟨139, true, (5073/15625)⟩, ⟨239, true, (166589/500000)⟩, ⟨14, true, (38201/100000)⟩, ⟨34, true, (23721/50000)⟩, ⟨125, true, (184221/250000)⟩, ⟨124, true, (356467/500000)⟩, ⟨39, true, (348677/500000)⟩, ⟨37, true, (102513/500000)⟩, ⟨57, false, (79587/250000)⟩, ⟨467, true, (28271/250000)⟩, ⟨567, true, (68517/500000)⟩, ⟨127, true, (308641/1000000)⟩, ⟨123, true, (185267/500000)⟩, ⟨79, true, (72677/250000)⟩, ⟨59, true, (356611/1000000)⟩, ⟨369, false, (281683/500000)⟩, ⟨25, true, (411907/1000000)⟩, ⟨78, true, (80037/500000)⟩, ⟨489, true, (175329/1000000)⟩, ⟨57, true, (152719/1000000)⟩, ⟨456, true, (130661/1000000)⟩, ⟨367, false, (57353/250000)⟩, ⟨128, false, (26152696417/31500500000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (26405392173/31500500000)⟩, ⟨39, false, (52244304203/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (26010428613/31500500000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (32144831328029/125500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (5490071387/31500500000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 18, 19, 20, 22, 29, 32, 35, 37, 39, 40, 41, 43, 45, 48, 52, 53, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.polynomial 15, [25, 2, 70, 55, 43], ⟨789, true, (581/5000)⟩⟩, ⟨.polynomial 16, [27, 31, 71, 53, 43], ⟨589, true, (4737/31250)⟩⟩, ⟨.polynomial 17, [26, 77, 59, 30, 68, 80, 43], ⟨236, true, (184891/1000000)⟩⟩, ⟨.polynomial 57, [69, 34, 53, 31, 26, 78, 44], ⟨267, true, (123053/1000000)⟩⟩, ⟨.polynomial 70, [52, 30, 3, 79, 13, 35, 44], ⟨679, true, (104861/1000000)⟩⟩, ⟨.polynomial 19, [73, 78, 59, 5, 21, 81, 41], ⟨57, true, (76429/500000)⟩⟩, ⟨.polynomial 58, [59, 31, 4, 82, 58, 35, 26], ⟨489, true, (175971/1000000)⟩⟩, ⟨.polynomial 21, [21, 74, 80, 75, 83, 23, 53], ⟨147, true, (107887/500000)⟩⟩]
def state51 : List Endpoint := [⟨147, true, (107887/500000)⟩, ⟨489, true, (175971/1000000)⟩, ⟨57, true, (76429/500000)⟩, ⟨679, true, (104861/1000000)⟩, ⟨267, true, (123053/1000000)⟩, ⟨236, true, (184891/1000000)⟩, ⟨589, true, (4737/31250)⟩, ⟨789, true, (581/5000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 59, [85, 74, 40, 87, 83, 25, 43], ⟨46, true, (112783/1000000)⟩⟩, ⟨.polynomial 23, [84, 21, 80, 68, 35, 66, 53], ⟨569, true, (170637/1000000)⟩⟩, ⟨.polynomial 24, [82, 12, 58, 28, 16, 65, 37], ⟨78, true, (160103/1000000)⟩⟩, ⟨.polynomial 26, [14, 6, 13, 83, 29, 59, 49], ⟨367, true, (97527/1000000)⟩⟩, ⟨.polynomial 27, [17, 60, 73, 8, 81, 33, 45], ⟨248, true, (39079/250000)⟩⟩, ⟨.polynomial 61, [13, 7, 80], ⟨25, true, (412831/1000000)⟩⟩, ⟨.polynomial 69, [22, 85, 78], ⟨29, true, (8877/31250)⟩⟩, ⟨.polynomial 31, [22, 58, 86], ⟨369, false, (563361/1000000)⟩⟩]
def state52 : List Endpoint := [⟨369, false, (563361/1000000)⟩, ⟨29, true, (8877/31250)⟩, ⟨25, true, (412831/1000000)⟩, ⟨248, true, (39079/250000)⟩, ⟨367, true, (97527/1000000)⟩, ⟨78, true, (160103/1000000)⟩, ⟨569, true, (170637/1000000)⟩, ⟨46, true, (112783/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 33, [91, 90, 17], ⟨15, true, (37447/100000)⟩⟩, ⟨.polynomial 34, [92, 88, 7], ⟨59, true, (356637/1000000)⟩⟩, ⟨.polynomial 62, [90, 89, 13], ⟨79, true, (290861/1000000)⟩⟩, ⟨.polynomial 35, [16, 85, 76], ⟨123, true, (370891/1000000)⟩⟩, ⟨.polynomial 38, [55, 86, 21], ⟨256, false, (27893/50000)⟩⟩, ⟨.polynomial 63, [88, 17, 43], ⟨256, true, (353087/1000000)⟩⟩, ⟨.polynomial 64, [88, 18, 72], ⟨127, true, (309053/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,1, false⟩, [70, 27, 99, 23, 6, 39, 77], ⟨157, true, (256399/1000000)⟩⟩]
def state53 : List Endpoint := [⟨157, true, (256399/1000000)⟩, ⟨127, true, (309053/1000000)⟩, ⟨256, true, (353087/1000000)⟩, ⟨256, false, (27893/50000)⟩, ⟨123, true, (370891/1000000)⟩, ⟨79, true, (290861/1000000)⟩, ⟨59, true, (356637/1000000)⟩, ⟨15, true, (37447/100000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(0,2,4), 7, 5,6, false⟩, [71, 28, 100, 24, 99, 2, 56], ⟨567, true, (8573/62500)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [71, 92, 19, 25, 40, 30, 87], ⟨347, true, (176553/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [69, 81, 7, 45, 103, 88, 78], ⟨457, true, (22563/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 8,9, false⟩, [70, 82, 8, 46, 97, 29], ⟨789, true, (5811/50000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [69, 29, 102, 103, 104, 1, 20], ⟨467, true, (28273/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,2, false⟩, [68, 19, 100, 104, 15, 14], ⟨26, true, (491/5000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 8,9, true⟩, [69, 20, 101, 105, 68, 28], ⟨689, false, (608119/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 0,5, false⟩, [66, 7, 8, 98, 77, 14], ⟨57, false, (317987/1000000)⟩⟩]
def state54 : List Endpoint := [⟨57, false, (317987/1000000)⟩, ⟨689, false, (608119/1000000)⟩, ⟨26, true, (491/5000)⟩, ⟨467, true, (28273/250000)⟩, ⟨789, true, (5811/50000)⟩, ⟨457, true, (22563/200000)⟩, ⟨347, true, (176553/1000000)⟩, ⟨567, true, (8573/62500)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 2,1, false⟩, [67, 8, 9, 99, 67], ⟨127, false, (489931/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 5,1, true⟩, [68, 9, 10, 100, 68], ⟨157, false, (437277/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 4,8, true⟩, [13, 9, 30, 101, 21, 87, 45], ⟨478, true, (19109/125000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 1,9, true⟩, [14, 10, 31, 102, 100, 86, 84], ⟨179, true, (69367/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,1, false⟩, [3, 86, 32, 102, 53, 28], ⟨146, true, (176289/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 5,8, true⟩, [21, 32, 92, 25, 95, 47, 35], ⟨578, true, (18823/125000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,3, false⟩, [7, 10, 33, 86, 45, 41, 56], ⟨37, true, (205053/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,3, false⟩, [8, 11, 34, 87, 36, 108, 52], ⟨237, true, (36823/250000)⟩⟩]
def state55 : List Endpoint := [⟨237, true, (36823/250000)⟩, ⟨37, true, (205053/1000000)⟩, ⟨578, true, (18823/125000)⟩, ⟨146, true, (176289/1000000)⟩, ⟨179, true, (69367/500000)⟩, ⟨478, true, (19109/125000)⟩, ⟨157, false, (437277/1000000)⟩, ⟨127, false, (489931/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨237, true, (36823/250000)⟩, ⟨37, true, (205053/1000000)⟩, ⟨578, true, (18823/125000)⟩, ⟨146, true, (176289/1000000)⟩, ⟨179, true, (69367/500000)⟩, ⟨478, true, (19109/125000)⟩, ⟨157, false, (437277/1000000)⟩, ⟨127, false, (489931/1000000)⟩, ⟨57, false, (317987/1000000)⟩, ⟨26, true, (491/5000)⟩, ⟨467, true, (28273/250000)⟩, ⟨789, true, (5811/50000)⟩, ⟨347, true, (176553/1000000)⟩, ⟨567, true, (8573/62500)⟩, ⟨157, true, (256399/1000000)⟩, ⟨127, true, (309053/1000000)⟩, ⟨123, true, (370891/1000000)⟩, ⟨79, true, (290861/1000000)⟩, ⟨59, true, (356637/1000000)⟩, ⟨369, false, (563361/1000000)⟩, ⟨25, true, (412831/1000000)⟩, ⟨248, true, (39079/250000)⟩, ⟨367, true, (97527/1000000)⟩, ⟨78, true, (160103/1000000)⟩, ⟨46, true, (112783/1000000)⟩, ⟨489, true, (175971/1000000)⟩, ⟨57, true, (76429/500000)⟩, ⟨679, true, (104861/1000000)⟩, ⟨389, true, (27363/250000)⟩, ⟨456, true, (130661/1000000)⟩, ⟨367, false, (57353/250000)⟩, ⟨128, false, (26152696417/31500500000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (26405392173/31500500000)⟩, ⟨39, false, (52244304203/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (26010428613/31500500000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (32144831328029/125500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (5490071387/31500500000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 14, 15, 16, 17, 20, 21, 22, 24, 26, 27, 28, 29, 31, 33, 34, 35, 42, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.polynomial 0, [69, 22], ⟨39, true, (697377/1000000)⟩⟩, ⟨.polynomial 42, [11, 48], ⟨124, true, (356471/500000)⟩⟩, ⟨.polynomial 1, [15, 49], ⟨125, true, (368509/500000)⟩⟩, ⟨.polynomial 65, [12, 71, 64], ⟨29, true, (1421/5000)⟩⟩, ⟨.polynomial 44, [5, 77, 16], ⟨34, true, (237303/500000)⟩⟩, ⟨.polynomial 45, [29, 76, 8], ⟨14, true, (47759/125000)⟩⟩, ⟨.polynomial 48, [32, 29, 8], ⟨58, true, (92709/200000)⟩⟩, ⟨.polynomial 49, [7, 67, 59], ⟨239, true, (83323/250000)⟩⟩]
def state56 : List Endpoint := [⟨239, true, (83323/250000)⟩, ⟨58, true, (92709/200000)⟩, ⟨14, true, (47759/125000)⟩, ⟨34, true, (237303/500000)⟩, ⟨29, true, (1421/5000)⟩, ⟨125, true, (368509/500000)⟩, ⟨124, true, (356471/500000)⟩, ⟨39, true, (697377/1000000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 50, [61, 60, 12], ⟨139, true, (162367/500000)⟩⟩, ⟨.polynomial 51, [19, 14, 54], ⟨468, true, (89741/250000)⟩⟩, ⟨.polynomial 52, [23, 12, 55], ⟨568, true, (23797/62500)⟩⟩, ⟨.polynomial 66, [56, 38, 22], ⟨689, true, (314081/1000000)⟩⟩, ⟨.polynomial 67, [32, 80, 8, 84, 48], ⟨26, true, (98219/1000000)⟩⟩, ⟨.polynomial 4, [88, 81, 12, 85, 49], ⟨36, true, (21613/125000)⟩⟩, ⟨.polynomial 5, [86, 81, 7, 82, 50], ⟨68, true, (163111/1000000)⟩⟩, ⟨.polynomial 6, [31, 36, 81, 13, 46], ⟨234, true, (149693/1000000)⟩⟩]
def state57 : List Endpoint := [⟨234, true, (149693/1000000)⟩, ⟨68, true, (163111/1000000)⟩, ⟨36, true, (21613/125000)⟩, ⟨26, true, (98219/1000000)⟩, ⟨689, true, (314081/1000000)⟩, ⟨568, true, (23797/62500)⟩, ⟨468, true, (89741/250000)⟩, ⟨139, true, (162367/500000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 7, [81, 31, 14, 80, 48], ⟨247, true, (138157/1000000)⟩⟩, ⟨.polynomial 8, [94, 45, 16, 83, 51], ⟨38, true, (99649/1000000)⟩⟩, ⟨.polynomial 9, [0, 75, 17, 76, 60], ⟨389, true, (6841/62500)⟩⟩, ⟨.polynomial 54, [16, 66, 82, 33, 26], ⟨156, true, (188573/1000000)⟩⟩, ⟨.polynomial 68, [46, 35, 90, 84, 26], ⟨27, true, (41843/250000)⟩⟩, ⟨.polynomial 15, [38, 2, 88, 73, 61], ⟨789, true, (58111/500000)⟩⟩, ⟨.polynomial 16, [40, 47, 89, 71, 61], ⟨589, true, (151863/1000000)⟩⟩, ⟨.polynomial 17, [39, 95, 77, 43, 86, 98, 61], ⟨236, true, (185071/1000000)⟩⟩]
def state58 : List Endpoint := [⟨236, true, (185071/1000000)⟩, ⟨589, true, (151863/1000000)⟩, ⟨789, true, (58111/500000)⟩, ⟨27, true, (41843/250000)⟩, ⟨156, true, (188573/1000000)⟩, ⟨389, true, (6841/62500)⟩, ⟨38, true, (99649/1000000)⟩, ⟨247, true, (138157/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 57, [87, 50, 71, 44, 39, 96, 62], ⟨267, true, (123261/1000000)⟩⟩, ⟨.polynomial 70, [70, 43, 3, 97, 13, 51, 62], ⟨679, true, (104947/1000000)⟩⟩, ⟨.polynomial 19, [91, 96, 77, 5, 23, 99, 59], ⟨57, true, (4779/31250)⟩⟩, ⟨.polynomial 58, [77, 44, 4, 100, 76, 50, 35], ⟨489, true, (35261/200000)⟩⟩, ⟨.polynomial 21, [22, 92, 98, 93, 101, 25, 71], ⟨147, true, (1079/5000)⟩⟩, ⟨.polynomial 59, [103, 92, 58, 105, 101, 27, 61], ⟨46, true, (7049/62500)⟩⟩, ⟨.polynomial 23, [102, 21, 98, 86, 48, 84, 71], ⟨569, true, (170649/1000000)⟩⟩, ⟨.polynomial 24, [100, 12, 76, 30, 16, 83, 50], ⟨78, true, (80059/500000)⟩⟩]
def state59 : List Endpoint := [⟨78, true, (80059/500000)⟩, ⟨569, true, (170649/1000000)⟩, ⟨46, true, (7049/62500)⟩, ⟨147, true, (1079/5000)⟩, ⟨489, true, (35261/200000)⟩, ⟨57, true, (4779/31250)⟩, ⟨679, true, (104947/1000000)⟩, ⟨267, true, (123261/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨78, true, (80059/500000)⟩, ⟨569, true, (170649/1000000)⟩, ⟨46, true, (7049/62500)⟩, ⟨147, true, (1079/5000)⟩, ⟨489, true, (35261/200000)⟩, ⟨57, true, (4779/31250)⟩, ⟨679, true, (104947/1000000)⟩, ⟨267, true, (123261/1000000)⟩, ⟨236, true, (185071/1000000)⟩, ⟨589, true, (151863/1000000)⟩, ⟨27, true, (41843/250000)⟩, ⟨156, true, (188573/1000000)⟩, ⟨389, true, (6841/62500)⟩, ⟨38, true, (99649/1000000)⟩, ⟨247, true, (138157/1000000)⟩, ⟨234, true, (149693/1000000)⟩, ⟨36, true, (21613/125000)⟩, ⟨26, true, (98219/1000000)⟩, ⟨568, true, (23797/62500)⟩, ⟨468, true, (89741/250000)⟩, ⟨239, true, (83323/250000)⟩, ⟨34, true, (237303/500000)⟩, ⟨125, true, (368509/500000)⟩, ⟨124, true, (356471/500000)⟩, ⟨39, true, (697377/1000000)⟩, ⟨37, true, (205053/1000000)⟩, ⟨467, true, (28273/250000)⟩, ⟨567, true, (8573/62500)⟩, ⟨456, true, (130661/1000000)⟩, ⟨367, false, (57353/250000)⟩, ⟨128, false, (26152696417/31500500000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (26405392173/31500500000)⟩, ⟨39, false, (52244304203/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (26010428613/31500500000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (32144831328029/125500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (5490071387/31500500000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 18, 19, 21, 22, 24, 27, 29, 30, 31, 33, 42, 45, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.polynomial 26, [13, 6, 12, 68, 24, 44, 34], ⟨367, true, (4877/50000)⟩⟩, ⟨.polynomial 27, [16, 45, 58, 8, 66, 27, 30], ⟨248, true, (9781/62500)⟩⟩, ⟨.polynomial 61, [12, 7, 65], ⟨25, true, (4133/10000)⟩⟩, ⟨.polynomial 69, [20, 70, 63], ⟨29, true, (284219/1000000)⟩⟩, ⟨.polynomial 31, [20, 43, 71], ⟨369, false, (281679/500000)⟩⟩, ⟨.polynomial 33, [76, 75, 16], ⟨15, true, (374573/1000000)⟩⟩, ⟨.polynomial 34, [77, 73, 7], ⟨59, true, (356649/1000000)⟩⟩, ⟨.polynomial 62, [75, 74, 13], ⟨79, true, (290947/1000000)⟩⟩]
def state60 : List Endpoint := [⟨79, true, (290947/1000000)⟩, ⟨59, true, (356649/1000000)⟩, ⟨15, true, (374573/1000000)⟩, ⟨369, false, (281679/500000)⟩, ⟨29, true, (284219/1000000)⟩, ⟨25, true, (4133/10000)⟩, ⟨248, true, (9781/62500)⟩, ⟨367, true, (4877/50000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 35, [16, 70, 61], ⟨123, true, (371071/1000000)⟩⟩, ⟨.polynomial 38, [40, 71, 20], ⟨256, false, (557757/1000000)⟩⟩, ⟨.polynomial 63, [73, 17, 37], ⟨256, true, (353429/1000000)⟩⟩, ⟨.polynomial 64, [73, 18, 57], ⟨127, true, (309261/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,1, false⟩, [55, 26, 84, 22, 6, 34, 62], ⟨157, true, (256467/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,6, false⟩, [56, 27, 85, 23, 84, 2, 41], ⟨567, true, (34309/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [56, 77, 19, 24, 35, 29, 72], ⟨347, true, (22079/125000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [54, 66, 7, 40, 88, 73, 63], ⟨457, true, (112819/1000000)⟩⟩]
def state61 : List Endpoint := [⟨457, true, (112819/1000000)⟩, ⟨347, true, (22079/125000)⟩, ⟨567, true, (34309/250000)⟩, ⟨157, true, (256467/1000000)⟩, ⟨127, true, (309261/1000000)⟩, ⟨256, true, (353429/1000000)⟩, ⟨256, false, (557757/1000000)⟩, ⟨123, true, (371071/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(0,3,9), 7, 8,9, false⟩, [55, 67, 8, 41, 82, 28], ⟨789, true, (116233/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [54, 28, 87, 88, 89, 1, 20], ⟨467, true, (14137/125000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,2, false⟩, [53, 19, 85, 89, 15, 14], ⟨26, true, (6143/62500)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 8,9, true⟩, [54, 20, 86, 90, 53, 28], ⟨689, false, (608079/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,1, false⟩, [51, 7, 8, 83, 51], ⟨127, false, (489863/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 5,1, true⟩, [52, 8, 9, 84, 52], ⟨157, false, (437069/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 4,8, true⟩, [12, 8, 29, 85, 20, 71, 41], ⟨478, true, (152969/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 1,9, true⟩, [13, 9, 30, 86, 84, 70, 68], ⟨179, true, (27753/200000)⟩⟩]
def state62 : List Endpoint := [⟨179, true, (27753/200000)⟩, ⟨478, true, (152969/1000000)⟩, ⟨157, false, (437069/1000000)⟩, ⟨127, false, (489863/1000000)⟩, ⟨689, false, (608079/1000000)⟩, ⟨26, true, (6143/62500)⟩, ⟨467, true, (14137/125000)⟩, ⟨789, true, (116233/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 4,1, false⟩, [3, 70, 31, 86, 47, 27], ⟨146, true, (551/3125)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 5,8, true⟩, [20, 31, 76, 24, 79, 43, 34], ⟨578, true, (75347/500000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,3, false⟩, [6, 9, 32, 70, 42, 39, 50], ⟨37, true, (51267/250000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,3, false⟩, [7, 10, 33, 71, 35, 92, 47], ⟨237, true, (147349/1000000)⟩⟩, ⟨.polynomial 0, [96, 27], ⟨39, true, (69739/100000)⟩⟩, ⟨.polynomial 42, [11, 75], ⟨124, true, (356473/500000)⟩⟩, ⟨.polynomial 1, [16, 76], ⟨125, true, (368543/500000)⟩⟩, ⟨.polynomial 65, [12, 98, 91], ⟨29, true, (4442/15625)⟩⟩]
def state63 : List Endpoint := [⟨29, true, (4442/15625)⟩, ⟨125, true, (368543/500000)⟩, ⟨124, true, (356473/500000)⟩, ⟨39, true, (69739/100000)⟩, ⟨237, true, (147349/1000000)⟩, ⟨37, true, (51267/250000)⟩, ⟨578, true, (75347/500000)⟩, ⟨146, true, (551/3125)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 44, [5, 104, 17], ⟨34, true, (4747/10000)⟩⟩, ⟨.polynomial 45, [35, 103, 8], ⟨14, true, (47763/125000)⟩⟩, ⟨.polynomial 48, [39, 34, 8], ⟨58, true, (23187/50000)⟩⟩, ⟨.polynomial 49, [7, 94, 86], ⟨239, true, (333349/1000000)⟩⟩, ⟨.polynomial 50, [88, 87, 12], ⟨139, true, (64953/200000)⟩⟩, ⟨.polynomial 51, [19, 14, 81], ⟨468, true, (71813/200000)⟩⟩, ⟨.polynomial 52, [24, 12, 82], ⟨568, true, (38093/100000)⟩⟩, ⟨.polynomial 66, [83, 45, 22], ⟨689, true, (15709/50000)⟩⟩]
def state64 : List Endpoint := [⟨689, true, (15709/50000)⟩, ⟨568, true, (38093/100000)⟩, ⟨468, true, (71813/200000)⟩, ⟨139, true, (64953/200000)⟩, ⟨239, true, (333349/1000000)⟩, ⟨58, true, (23187/50000)⟩, ⟨14, true, (47763/125000)⟩, ⟨34, true, (4747/10000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def kept65 : List Endpoint := [⟨689, true, (15709/50000)⟩, ⟨568, true, (38093/100000)⟩, ⟨468, true, (71813/200000)⟩, ⟨139, true, (64953/200000)⟩, ⟨239, true, (333349/1000000)⟩, ⟨58, true, (23187/50000)⟩, ⟨14, true, (47763/125000)⟩, ⟨34, true, (4747/10000)⟩, ⟨29, true, (4442/15625)⟩, ⟨125, true, (368543/500000)⟩, ⟨124, true, (356473/500000)⟩, ⟨39, true, (69739/100000)⟩, ⟨37, true, (51267/250000)⟩, ⟨157, false, (437069/1000000)⟩, ⟨127, false, (489863/1000000)⟩, ⟨467, true, (14137/125000)⟩, ⟨567, true, (34309/250000)⟩, ⟨157, true, (256467/1000000)⟩, ⟨127, true, (309261/1000000)⟩, ⟨123, true, (371071/1000000)⟩, ⟨79, true, (290947/1000000)⟩, ⟨59, true, (356649/1000000)⟩, ⟨369, false, (281679/500000)⟩, ⟨25, true, (4133/10000)⟩, ⟨248, true, (9781/62500)⟩, ⟨489, true, (35261/200000)⟩, ⟨57, true, (4779/31250)⟩, ⟨389, true, (6841/62500)⟩, ⟨456, true, (130661/1000000)⟩, ⟨367, false, (57353/250000)⟩, ⟨128, false, (26152696417/31500500000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (26405392173/31500500000)⟩, ⟨39, false, (52244304203/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (26010428613/31500500000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (32144831328029/125500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (5490071387/31500500000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked65 : references state64 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 18, 19, 22, 26, 27, 28, 31, 32, 33, 35, 37, 38, 44, 45, 52, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept65 := by decide +kernel

def steps65 : List Step := [⟨.polynomial 67, [23, 67, 8, 71, 35], ⟨26, true, (49149/500000)⟩⟩, ⟨.polynomial 4, [75, 68, 12, 72, 36], ⟨36, true, (86453/500000)⟩⟩, ⟨.polynomial 5, [73, 68, 7, 69, 37], ⟨68, true, (81569/500000)⟩⟩, ⟨.polynomial 6, [22, 27, 68, 13, 33], ⟨234, true, (149807/1000000)⟩⟩, ⟨.polynomial 7, [68, 22, 14, 67, 35], ⟨247, true, (138197/1000000)⟩⟩, ⟨.polynomial 8, [81, 32, 16, 70, 38], ⟨38, true, (99651/1000000)⟩⟩, ⟨.polynomial 9, [0, 62, 17, 63, 47], ⟨389, true, (54729/500000)⟩⟩, ⟨.polynomial 54, [16, 53, 69, 24, 21], ⟨156, true, (1509/8000)⟩⟩]
def state65 : List Endpoint := [⟨156, true, (1509/8000)⟩, ⟨389, true, (54729/500000)⟩, ⟨38, true, (99651/1000000)⟩, ⟨247, true, (138197/1000000)⟩, ⟨234, true, (149807/1000000)⟩, ⟨68, true, (81569/500000)⟩, ⟨36, true, (86453/500000)⟩, ⟨26, true, (49149/500000)⟩] ++ kept65
theorem checked65 : replayWithCorners facts clauses kept65 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 68, [34, 26, 77, 71, 21], ⟨27, true, (83787/500000)⟩⟩, ⟨.polynomial 15, [29, 2, 75, 60, 48], ⟨789, true, (58117/500000)⟩⟩, ⟨.polynomial 16, [31, 35, 76, 58, 48], ⟨589, true, (152007/1000000)⟩⟩, ⟨.polynomial 17, [30, 82, 64, 34, 73, 85, 48], ⟨236, true, (185163/1000000)⟩⟩, ⟨.polynomial 57, [74, 38, 58, 35, 30, 83, 49], ⟨267, true, (61683/500000)⟩⟩, ⟨.polynomial 70, [57, 34, 3, 84, 13, 39, 49], ⟨679, true, (3281/31250)⟩⟩, ⟨.polynomial 19, [78, 83, 64, 5, 23, 86, 46], ⟨57, true, (38241/250000)⟩⟩, ⟨.polynomial 21, [21, 78, 84, 79, 87, 24, 57], ⟨147, true, (107907/500000)⟩⟩]
def state66 : List Endpoint := [⟨147, true, (107907/500000)⟩, ⟨57, true, (38241/250000)⟩, ⟨679, true, (3281/31250)⟩, ⟨267, true, (61683/500000)⟩, ⟨236, true, (185163/1000000)⟩, ⟨589, true, (152007/1000000)⟩, ⟨789, true, (58117/500000)⟩, ⟨27, true, (83787/500000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 59, [89, 78, 44, 91, 87, 26, 47], ⟨46, true, (22557/200000)⟩⟩, ⟨.polynomial 23, [88, 20, 84, 72, 38, 70, 57], ⟨569, true, (34131/200000)⟩⟩, ⟨.polynomial 24, [86, 11, 62, 29, 15, 69, 40], ⟨78, true, (80063/500000)⟩⟩, ⟨.polynomial 26, [13, 5, 12, 87, 30, 63, 53], ⟨367, true, (97547/1000000)⟩⟩, ⟨.polynomial 27, [16, 64, 77, 7, 85, 35, 49], ⟨248, true, (156587/1000000)⟩⟩, ⟨.polynomial 61, [12, 6, 84], ⟨25, true, (206769/500000)⟩⟩, ⟨.polynomial 69, [21, 89, 82], ⟨29, true, (142149/500000)⟩⟩, ⟨.polynomial 31, [21, 62, 90], ⟨369, false, (140839/250000)⟩⟩]
def state67 : List Endpoint := [⟨369, false, (140839/250000)⟩, ⟨29, true, (142149/500000)⟩, ⟨25, true, (206769/500000)⟩, ⟨248, true, (156587/1000000)⟩, ⟨367, true, (97547/1000000)⟩, ⟨78, true, (80063/500000)⟩, ⟨569, true, (34131/200000)⟩, ⟨46, true, (22557/200000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 33, [95, 94, 16], ⟨15, true, (2997/8000)⟩⟩, ⟨.polynomial 34, [96, 92, 7], ⟨59, true, (71331/200000)⟩⟩, ⟨.polynomial 62, [94, 93, 12], ⟨79, true, (18187/62500)⟩⟩, ⟨.polynomial 35, [15, 89, 80], ⟨123, true, (371163/1000000)⟩⟩, ⟨.polynomial 38, [59, 90, 20], ⟨256, false, (111541/200000)⟩⟩, ⟨.polynomial 63, [92, 16, 45], ⟨256, true, (176801/500000)⟩⟩, ⟨.polynomial 64, [92, 17, 76], ⟨127, true, (154683/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,1, false⟩, [74, 26, 103, 22, 6, 40, 81], ⟨157, true, (256501/1000000)⟩⟩]
def state68 : List Endpoint := [⟨157, true, (256501/1000000)⟩, ⟨127, true, (154683/500000)⟩, ⟨256, true, (176801/500000)⟩, ⟨256, false, (111541/200000)⟩, ⟨123, true, (371163/1000000)⟩, ⟨79, true, (18187/62500)⟩, ⟨59, true, (71331/200000)⟩, ⟨15, true, (2997/8000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.barycentric ⟨(0,2,4), 7, 5,6, false⟩, [75, 27, 104, 23, 103, 2, 60], ⟨567, true, (137271/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [75, 96, 18, 24, 40, 29, 91], ⟨347, true, (176671/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [73, 85, 7, 46, 107, 92, 82], ⟨457, true, (5641/50000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 8,9, false⟩, [74, 86, 8, 47, 101, 28], ⟨789, true, (1453/12500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [73, 28, 106, 107, 108, 1, 20], ⟨467, true, (56549/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,2, false⟩, [72, 19, 104, 108, 15, 14], ⟨26, true, (24583/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 8,9, true⟩, [73, 20, 105, 109, 72, 27], ⟨689, false, (608059/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,1, false⟩, [70, 7, 8, 102, 70], ⟨127, false, (489829/1000000)⟩⟩]
def state69 : List Endpoint := [⟨127, false, (489829/1000000)⟩, ⟨689, false, (608059/1000000)⟩, ⟨26, true, (24583/250000)⟩, ⟨467, true, (56549/500000)⟩, ⟨789, true, (1453/12500)⟩, ⟨457, true, (5641/50000)⟩, ⟨347, true, (176671/1000000)⟩, ⟨567, true, (137271/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def kept70 : List Endpoint := [⟨127, false, (489829/1000000)⟩, ⟨689, false, (608059/1000000)⟩, ⟨26, true, (24583/250000)⟩, ⟨467, true, (56549/500000)⟩, ⟨789, true, (1453/12500)⟩, ⟨347, true, (176671/1000000)⟩, ⟨567, true, (137271/1000000)⟩, ⟨157, true, (256501/1000000)⟩, ⟨127, true, (154683/500000)⟩, ⟨256, false, (111541/200000)⟩, ⟨123, true, (371163/1000000)⟩, ⟨59, true, (71331/200000)⟩, ⟨369, false, (140839/250000)⟩, ⟨25, true, (206769/500000)⟩, ⟨248, true, (156587/1000000)⟩, ⟨367, true, (97547/1000000)⟩, ⟨78, true, (80063/500000)⟩, ⟨46, true, (22557/200000)⟩, ⟨147, true, (107907/500000)⟩, ⟨57, true, (38241/250000)⟩, ⟨679, true, (3281/31250)⟩, ⟨267, true, (61683/500000)⟩, ⟨236, true, (185163/1000000)⟩, ⟨589, true, (152007/1000000)⟩, ⟨389, true, (54729/500000)⟩, ⟨38, true, (99651/1000000)⟩, ⟨36, true, (86453/500000)⟩, ⟨568, true, (38093/100000)⟩, ⟨468, true, (71813/200000)⟩, ⟨239, true, (333349/1000000)⟩, ⟨124, true, (356473/500000)⟩, ⟨39, true, (69739/100000)⟩, ⟨239, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (52244304203/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (26010428613/31500500000)⟩, ⟨25, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (32144831328029/125500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (5490071387/31500500000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked70 : references state69 [0, 1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 14, 16, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28, 29, 33, 34, 38, 41, 42, 44, 50, 51, 73, 75, 76, 77, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 116] = some kept70 := by decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(2,5,6), 7, 4,8, true⟩, [9, 6, 21, 58, 14, 45, 28], ⟨478, true, (76509/500000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 1,9, true⟩, [10, 7, 22, 59, 57, 44, 42], ⟨179, true, (138781/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,1, false⟩, [2, 44, 23, 59, 32, 20], ⟨146, true, (11021/62500)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 5,8, true⟩, [15, 23, 49, 18, 52, 30, 26], ⟨578, true, (150749/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,3, false⟩, [5, 8, 24, 44, 30, 29, 35], ⟨37, true, (51269/250000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,3, false⟩, [6, 9, 25, 45, 27, 65, 34], ⟨237, true, (73689/500000)⟩⟩, ⟨.polynomial 0, [69, 21], ⟨39, true, (697397/1000000)⟩⟩, ⟨.polynomial 42, [10, 49], ⟨124, true, (178237/250000)⟩⟩]
def state70 : List Endpoint := [⟨124, true, (178237/250000)⟩, ⟨39, true, (697397/1000000)⟩, ⟨237, true, (73689/500000)⟩, ⟨37, true, (51269/250000)⟩, ⟨578, true, (150749/1000000)⟩, ⟨146, true, (11021/62500)⟩, ⟨179, true, (138781/1000000)⟩, ⟨478, true, (76509/500000)⟩] ++ kept70
theorem checked70 : replayWithCorners facts clauses kept70 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 1, [14, 50], ⟨125, true, (737121/1000000)⟩⟩, ⟨.polynomial 65, [11, 71, 64], ⟨29, true, (71083/250000)⟩⟩, ⟨.polynomial 44, [5, 77, 15], ⟨34, true, (474747/1000000)⟩⟩, ⟨.polynomial 45, [28, 76, 8], ⟨14, true, (382121/1000000)⟩⟩, ⟨.polynomial 48, [31, 28, 8], ⟨58, true, (463839/1000000)⟩⟩, ⟨.polynomial 49, [7, 67, 59], ⟨239, true, (166689/500000)⟩⟩, ⟨.polynomial 50, [61, 60, 12], ⟨139, true, (324781/1000000)⟩⟩, ⟨.polynomial 51, [18, 14, 55], ⟨468, true, (89779/250000)⟩⟩]
def state71 : List Endpoint := [⟨468, true, (89779/250000)⟩, ⟨139, true, (324781/1000000)⟩, ⟨239, true, (166689/500000)⟩, ⟨58, true, (463839/1000000)⟩, ⟨14, true, (382121/1000000)⟩, ⟨34, true, (474747/1000000)⟩, ⟨29, true, (71083/250000)⟩, ⟨125, true, (737121/1000000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 66, [56, 36, 20], ⟨689, true, (39279/125000)⟩⟩, ⟨.polynomial 67, [30, 79, 7, 83, 50], ⟨26, true, (98337/1000000)⟩⟩, ⟨.polynomial 5, [84, 79, 5, 80, 51], ⟨68, true, (10197/62500)⟩⟩, ⟨.polynomial 8, [89, 43, 12, 79, 51], ⟨38, true, (24913/250000)⟩⟩, ⟨.polynomial 9, [0, 71, 13, 72, 58], ⟨389, true, (109459/1000000)⟩⟩, ⟨.polynomial 54, [12, 63, 78, 28, 21], ⟨156, true, (188651/1000000)⟩⟩, ⟨.polynomial 17, [32, 88, 70, 35, 79, 91, 57], ⟨236, true, (185209/1000000)⟩⟩, ⟨.polynomial 57, [80, 42, 65, 36, 31, 89, 58], ⟨267, true, (123419/1000000)⟩⟩]
def state72 : List Endpoint := [⟨267, true, (123419/1000000)⟩, ⟨236, true, (185209/1000000)⟩, ⟨156, true, (188651/1000000)⟩, ⟨389, true, (109459/1000000)⟩, ⟨38, true, (24913/250000)⟩, ⟨68, true, (10197/62500)⟩, ⟨26, true, (98337/1000000)⟩, ⟨689, true, (39279/125000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def kept73 : List Endpoint := [⟨267, true, (123419/1000000)⟩, ⟨236, true, (185209/1000000)⟩, ⟨156, true, (188651/1000000)⟩, ⟨389, true, (109459/1000000)⟩, ⟨68, true, (10197/62500)⟩, ⟨26, true, (98337/1000000)⟩, ⟨689, true, (39279/125000)⟩, ⟨468, true, (89779/250000)⟩, ⟨139, true, (324781/1000000)⟩, ⟨239, true, (166689/500000)⟩, ⟨14, true, (382121/1000000)⟩, ⟨34, true, (474747/1000000)⟩, ⟨125, true, (737121/1000000)⟩, ⟨124, true, (178237/250000)⟩, ⟨39, true, (697397/1000000)⟩, ⟨37, true, (51269/250000)⟩, ⟨478, true, (76509/500000)⟩, ⟨789, true, (1453/12500)⟩, ⟨567, true, (137271/1000000)⟩, ⟨59, true, (71331/200000)⟩, ⟨369, false, (140839/250000)⟩, ⟨57, true, (38241/250000)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (52244304203/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨25, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (5490071387/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked73 : references state72 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 12, 13, 15, 16, 17, 19, 23, 28, 30, 35, 36, 43, 58, 59, 60, 61, 63, 64, 66, 67, 68, 70, 72, 74, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94] = some kept73 := by decide +kernel

def steps73 : List Step := [⟨.polynomial 70, [27, 19, 17, 47, 6, 21, 22], ⟨679, true, (21003/200000)⟩⟩, ⟨.polynomial 21, [11, 40, 46, 41, 49, 13, 27], ⟨147, true, (215821/1000000)⟩⟩, ⟨.polynomial 23, [49, 10, 45, 35, 21, 34, 27], ⟨569, true, (85329/500000)⟩⟩, ⟨.polynomial 24, [47, 6, 30, 17, 7, 34, 23], ⟨78, true, (16013/100000)⟩⟩, ⟨.polynomial 69, [9, 47, 40], ⟨29, true, (284337/1000000)⟩⟩, ⟨.polynomial 32, [53, 1, 21], ⟨48, true, (101537/250000)⟩⟩, ⟨.polynomial 33, [53, 52, 8], ⟨15, true, (374651/1000000)⟩⟩, ⟨.polynomial 34, [54, 50, 4], ⟨59, true, (178329/500000)⟩⟩]
def state73 : List Endpoint := [⟨59, true, (178329/500000)⟩, ⟨15, true, (374651/1000000)⟩, ⟨48, true, (101537/250000)⟩, ⟨29, true, (284337/1000000)⟩, ⟨78, true, (16013/100000)⟩, ⟨569, true, (85329/500000)⟩, ⟨147, true, (215821/1000000)⟩, ⟨679, true, (21003/200000)⟩] ++ kept73
theorem checked73 : replayWithCorners facts clauses kept73 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 62, [52, 51, 7], ⟨79, true, (58203/200000)⟩⟩, ⟨.polynomial 35, [10, 47, 41], ⟨123, true, (371209/1000000)⟩⟩, ⟨.polynomial 63, [49, 10, 28], ⟨256, true, (35369/100000)⟩⟩, ⟨.polynomial 64, [49, 11, 39], ⟨127, true, (309419/1000000)⟩⟩, ⟨.polynomial 71, [5], ⟨13, true, (374651/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [37, 44, 4, 28, 62, 48, 43], ⟨457, true, (112821/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [37, 16, 60, 61, 62, 0, 12], ⟨467, true, (113099/1000000)⟩⟩]
def state74 : List Endpoint := [⟨467, true, (113099/1000000)⟩, ⟨457, true, (112821/1000000)⟩, ⟨13, true, (374651/1000000)⟩, ⟨127, true, (309419/1000000)⟩, ⟨256, true, (35369/100000)⟩, ⟨123, true, (371209/1000000)⟩, ⟨79, true, (58203/200000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 3]), (-1,[0, 2]), (1,[0]), ((-474747/1000000),[])]
def factor1 : Polynomial := [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12]), ((-697397/1000000),[])]
def factor2 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-374651/1000000),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-101537/250000),[])]
def factor4 : Polynomial := [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12]), ((-347/500),[])]
def factor5 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-178329/500000),[])]
def factor6 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-166689/500000),[])]
def factor7 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-371209/1000000),[])]
def factor8 : Polynomial := [(1,[5]), (-1,[1, 5]), (1,[1, 3]), ((-178237/250000),[])]
def factor9 : Polynomial := [(1,[4, 5]), (-1,[1, 5]), (1,[1]), ((-737121/1000000),[])]
def factor10 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-279/1000),[])]
def factor11 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-89779/250000),[])]
def factor14 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-279/1000),[])]
def factor17 : Polynomial := [(-1,[8, 11]), (1,[7, 8]), (1,[6, 11]), (1,[9, 10]), (-1,[6, 9]), (-1,[7, 10]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[4, 7]), (-1,[0, 4]), (-1,[6]), (1,[0, 6]), ((-93/1000),[])]
def factor19 : Polynomial := [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-93/1000),[])]
def factor22 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5]), ((-309419/1000000),[])]
def factor24 : Polynomial := [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1]), ((-35369/100000),[])]
def factor25 : Polynomial := [(1,[5]),(-1,[3])]
def factor26 : Polynomial := [(1,[2]),(-1,[4])]
def factor27 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor32 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12]), ((-284337/1000000),[])]
def factor34 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor35 : Polynomial := [(1,[6, 9]), (-1,[3, 6]), (-1,[9]), (-1,[7, 8]), (1,[7]), (1,[3, 8]), ((-113099/1000000),[])]
def factor36 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor37 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state74, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨34, true, (474747/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,4) true hs (by decide) (by decide +kernel)
    change (((474747/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,4)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨39, true, (697397/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,9) true hs (by decide) (by decide +kernel)
    change (((697397/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (374651/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((374651/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (101537/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((101537/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨89, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,8,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (178329/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((178329/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (166689/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((166689/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (371209/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((371209/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨124, true, (178237/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,1) true hs (by decide) (by decide +kernel)
    change (((178237/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,1)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨125, true, (737121/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,1) true hs (by decide) (by decide +kernel)
    change (((737121/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,1)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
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
  · have he := hb (⟨468, true, (89779/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((89779/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨678, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨56, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,6)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨127, true, (309419/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,7) false hs (by decide) (by decide +kernel)
    change (((309419/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,7)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨256, true, (35369/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)
    change (((35369/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨29, true, (284337/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)
    change (((284337/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,9)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨467, true, (113099/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,7) true hs (by decide) (by decide +kernel)
    change (((113099/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,7)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]

def terminalBox : Box := [((25859/200000),(20257/50000)), ((153753/1000000),(44287/100000)), ((784363/1000000),(2728/3125)), ((22423/40000),(861197/1000000)), ((784363/1000000),(2728/3125)), ((341511/500000),(861197/1000000)), ((152393/1000000),(176181/500000)), ((94519/250000),(76363/125000)), ((407367/1000000),(604761/1000000)), ((345701/1000000),(295829/500000)), ((184767/200000),1), ((25859/200000),(86013/200000)), ((4059/20000),(232883/500000)), ((8631/10000),1)]

def box0 : Box := [((31/251),(112263/250000)), ((31/251),(31657/55000)), ((22689/31250),(220/251)), ((529653/1000000),(220/251)), ((26521/50000),(220/251)), ((22613/40000),(220/251)), ((31/251),(208637/500000)), ((88279/250000),(161721/250000)), ((370523/1000000),(678587/1000000)), ((146783/500000),(325673/500000)), ((79179/100000),1), ((31/251),(470347/1000000)), ((31/251),(494063/1000000)), ((424777/500000),1)]
def cutGroup0 : List Cut := [⟨0,3,true,(476071/1000000)⟩, ⟨1,2,true,(22689/31250)⟩, ⟨1,13,true,(424777/500000)⟩, ⟨2,0,false,(112263/250000)⟩, ⟨3,3,true,(529653/1000000)⟩, ⟨3,11,false,(470347/1000000)⟩, ⟨4,10,true,(79179/100000)⟩, ⟨5,4,true,(26521/50000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmppp.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(112263/250000)), ((31/251),(452979/1000000)), ((22689/31250),(220/251)), ((529653/1000000),(220/251)), ((777159/1000000),(220/251)), ((670913/1000000),(220/251)), ((31/251),(208637/500000)), ((88279/250000),(161721/250000)), ((370523/1000000),(678587/1000000)), ((146783/500000),(325673/500000)), ((435377/500000),1), ((31/251),(470347/1000000)), ((96831/500000),(23479/50000)), ((424777/500000),1)]
def cutGroup1 : List Cut := [⟨5,12,false,(23479/50000)⟩, ⟨6,1,false,(543117/1000000)⟩, ⟨7,1,false,(452979/1000000)⟩, ⟨8,5,true,(288759/500000)⟩, ⟨9,4,true,(777159/1000000)⟩, ⟨9,5,true,(670913/1000000)⟩, ⟨10,12,true,(96831/500000)⟩, ⟨11,10,true,(435377/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(112263/250000)), ((31/251),(452979/1000000)), ((22689/31250),(220/251)), ((529653/1000000),(220/251)), ((777159/1000000),(220/251)), ((670913/1000000),(863803/1000000)), ((201/1600),(410527/1000000)), ((88279/250000),(633893/1000000)), ((603/1600),(678587/1000000)), ((76883/250000),(325673/500000)), ((435377/500000),1), ((31/251),(58347/125000)), ((96831/500000),(23479/50000)), ((849729/1000000),1)]
def cutGroup2 : List Cut := [⟨12,5,false,(863803/1000000)⟩, ⟨12,13,true,(849729/1000000)⟩, ⟨13,11,false,(58347/125000)⟩, ⟨14,6,true,(201/1600)⟩, ⟨15,6,false,(410527/1000000)⟩, ⟨15,7,false,(633893/1000000)⟩, ⟨16,8,true,(603/1600)⟩, ⟨17,9,true,(76883/250000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(89757/200000)), ((31/251),(452979/1000000)), ((22689/31250),(220/251)), ((529653/1000000),(220/251)), ((777159/1000000),(220/251)), ((670913/1000000),(863803/1000000)), ((28107/200000),(370503/1000000)), ((71047/200000),(633893/1000000)), ((389343/1000000),(31679/50000)), ((76883/250000),(646023/1000000)), ((435377/500000),1), ((31/251),(58347/125000)), ((96831/500000),(23479/50000)), ((849729/1000000),1)]
def cutGroup3 : List Cut := [⟨18,0,false,(89757/200000)⟩, ⟨18,6,false,(404283/1000000)⟩, ⟨18,7,true,(71047/200000)⟩, ⟨19,9,false,(646023/1000000)⟩, ⟨20,8,false,(31679/50000)⟩, ⟨21,6,true,(28107/200000)⟩, ⟨22,6,false,(370503/1000000)⟩, ⟨23,8,true,(389343/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31/251),(89757/200000)), ((31/251),(452979/1000000)), ((777159/1000000),(1399/1600)), ((540843/1000000),(863379/1000000)), ((777159/1000000),(1399/1600)), ((670913/1000000),(863803/1000000)), ((28107/200000),(367753/1000000)), ((71047/200000),(633893/1000000)), ((389343/1000000),(31679/50000)), ((76883/250000),(646023/1000000)), ((435377/500000),1), ((31/251),(223233/500000)), ((96831/500000),(23479/50000)), ((849729/1000000),1)]
def cutGroup4 : List Cut := [⟨24,6,false,(367753/1000000)⟩, ⟨25,3,false,(863803/1000000)⟩, ⟨26,2,true,(777159/1000000)⟩, ⟨27,2,false,(1399/1600)⟩, ⟨27,3,true,(540843/1000000)⟩, ⟨27,11,false,(223233/500000)⟩, ⟨28,4,false,(1399/1600)⟩, ⟨29,3,false,(863379/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((62109/500000),(434901/1000000)), ((33379/250000),(452979/1000000)), ((777159/1000000),(1399/1600)), ((540843/1000000),(863379/1000000)), ((777159/1000000),(1399/1600)), ((670913/1000000),(863379/1000000)), ((28107/200000),(367753/1000000)), ((71047/200000),(633893/1000000)), ((389343/1000000),(31679/50000)), ((76883/250000),(646023/1000000)), ((435377/500000),1), ((31/251),(223233/500000)), ((96831/500000),(46713/100000)), ((427551/500000),1)]
def cutGroup5 : List Cut := [⟨30,5,false,(863379/1000000)⟩, ⟨31,1,true,(125697/1000000)⟩, ⟨32,0,true,(62109/500000)⟩, ⟨33,1,true,(33379/250000)⟩, ⟨1,0,false,(87441/200000)⟩, ⟨1,13,true,(427551/500000)⟩, ⟨2,0,false,(434901/1000000)⟩, ⟨5,12,false,(46713/100000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((62109/500000),(434901/1000000)), ((33379/250000),(222213/500000)), ((777159/1000000),(873959/1000000)), ((271433/500000),(863379/1000000)), ((783437/1000000),(1399/1600)), ((340383/500000),(863379/1000000)), ((28107/200000),(367753/1000000)), ((71047/200000),(633893/1000000)), ((389343/1000000),(31679/50000)), ((76883/250000),(646023/1000000)), ((458637/500000),1), ((125529/1000000),(223233/500000)), ((100713/500000),(46713/100000)), ((427551/500000),1)]
def cutGroup6 : List Cut := [⟨34,11,true,(125529/1000000)⟩, ⟨7,1,false,(222213/500000)⟩, ⟨9,4,true,(783437/1000000)⟩, ⟨9,5,true,(340383/500000)⟩, ⟨10,12,true,(100713/500000)⟩, ⟨11,2,false,(873959/1000000)⟩, ⟨11,3,true,(271433/500000)⟩, ⟨11,10,true,(458637/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((62109/500000),(421449/1000000)), ((33379/250000),(222213/500000)), ((777159/1000000),(873959/1000000)), ((271433/500000),(863379/1000000)), ((783437/1000000),(1399/1600)), ((340383/500000),(861803/1000000)), ((28107/200000),(367753/1000000)), ((71047/200000),(616811/1000000)), ((389343/1000000),(31679/50000)), ((329157/1000000),(626667/1000000)), ((458637/500000),1), ((125529/1000000),(445543/1000000)), ((100713/500000),(46713/100000)), ((215167/250000),1)]
def cutGroup7 : List Cut := [⟨11,11,false,(223021/500000)⟩, ⟨12,5,false,(861803/1000000)⟩, ⟨12,13,true,(215167/250000)⟩, ⟨13,11,false,(445543/1000000)⟩, ⟨15,7,false,(616811/1000000)⟩, ⟨16,0,false,(421449/1000000)⟩, ⟨17,9,true,(329157/1000000)⟩, ⟨35,9,false,(626667/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((62109/500000),(208349/500000)), ((33379/250000),(222213/500000)), ((777159/1000000),(873959/1000000)), ((271433/500000),(863379/1000000)), ((783437/1000000),(1399/1600)), ((340383/500000),(861803/1000000)), ((145869/1000000),(177967/500000)), ((18567/50000),(616811/1000000)), ((398557/1000000),(15307/25000)), ((329157/1000000),(606707/1000000)), ((458637/500000),1), ((125529/1000000),(445543/1000000)), ((100713/500000),(46713/100000)), ((215167/250000),1)]
def cutGroup8 : List Cut := [⟨18,0,false,(208349/500000)⟩, ⟨18,7,true,(18567/50000)⟩, ⟨19,9,false,(606707/1000000)⟩, ⟨20,8,false,(15307/25000)⟩, ⟨21,6,true,(145869/1000000)⟩, ⟨22,6,false,(365431/1000000)⟩, ⟨23,8,true,(398557/1000000)⟩, ⟨24,6,false,(177967/500000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((157/1250),(208349/500000)), ((33379/250000),(222213/500000)), ((783437/1000000),(873677/1000000)), ((138759/250000),(861803/1000000)), ((783437/1000000),(873959/1000000)), ((340383/500000),(861803/1000000)), ((145869/1000000),(177967/500000)), ((18567/50000),(616811/1000000)), ((398557/1000000),(15307/25000)), ((329157/1000000),(606707/1000000)), ((458637/500000),1), ((157/1250),(432367/1000000)), ((100713/500000),(46713/100000)), ((215167/250000),1)]
def cutGroup9 : List Cut := [⟨25,3,false,(861803/1000000)⟩, ⟨26,2,true,(783437/1000000)⟩, ⟨26,4,false,(873959/1000000)⟩, ⟨36,0,true,(157/1250)⟩, ⟨37,11,true,(157/1250)⟩, ⟨27,2,false,(873677/1000000)⟩, ⟨27,3,true,(138759/250000)⟩, ⟨27,11,false,(432367/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((7853/62500),(208349/500000)), ((153753/1000000),(44287/100000)), ((783437/1000000),(873677/1000000)), ((138759/250000),(861659/1000000)), ((783437/1000000),(873677/1000000)), ((340383/500000),(861659/1000000)), ((145869/1000000),(177967/500000)), ((18567/50000),(616811/1000000)), ((398557/1000000),(15307/25000)), ((329157/1000000),(606707/1000000)), ((458637/500000),1), ((6459/50000),(432367/1000000)), ((100713/500000),(232883/500000)), ((215167/250000),1)]
def cutGroup10 : List Cut := [⟨28,4,false,(873677/1000000)⟩, ⟨29,3,false,(861659/1000000)⟩, ⟨30,5,false,(861659/1000000)⟩, ⟨32,0,true,(7853/62500)⟩, ⟨33,1,true,(153753/1000000)⟩, ⟨5,12,false,(232883/500000)⟩, ⟨34,11,true,(6459/50000)⟩, ⟨7,1,false,(44287/100000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((7853/62500),(208349/500000)), ((153753/1000000),(44287/100000)), ((783437/1000000),(436517/500000)), ((69827/125000),(861659/1000000)), ((784363/1000000),(873677/1000000)), ((341511/500000),(172269/200000)), ((145869/1000000),(177967/500000)), ((18567/50000),(616811/1000000)), ((398557/1000000),(15307/25000)), ((329157/1000000),(606707/1000000)), ((184767/200000),1), ((6459/50000),(432223/1000000)), ((4059/20000),(232883/500000)), ((215167/250000),1)]
def cutGroup11 : List Cut := [⟨9,4,true,(784363/1000000)⟩, ⟨9,5,true,(341511/500000)⟩, ⟨10,12,true,(4059/20000)⟩, ⟨11,2,false,(436517/500000)⟩, ⟨11,3,true,(69827/125000)⟩, ⟨11,10,true,(184767/200000)⟩, ⟨11,11,false,(432223/1000000)⟩, ⟨12,5,false,(172269/200000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def box12 : Box := [((7853/62500),(20257/50000)), ((153753/1000000),(44287/100000)), ((783437/1000000),(436517/500000)), ((69827/125000),(861659/1000000)), ((784363/1000000),(873677/1000000)), ((341511/500000),(172269/200000)), ((145869/1000000),(177967/500000)), ((94519/250000),(76363/125000)), ((398557/1000000),(604761/1000000)), ((345701/1000000),(295829/500000)), ((184767/200000),1), ((6459/50000),(432223/1000000)), ((4059/20000),(232883/500000)), ((8631/10000),1)]
def cutGroup12 : List Cut := [⟨12,13,true,(8631/10000)⟩, ⟨15,7,false,(76363/125000)⟩, ⟨16,0,false,(50709/125000)⟩, ⟨17,9,true,(345701/1000000)⟩, ⟨18,0,false,(20257/50000)⟩, ⟨18,7,true,(94519/250000)⟩, ⟨19,9,false,(295829/500000)⟩, ⟨20,8,false,(604761/1000000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some box12 := by
  decide +kernel

def box13 : Box := [((25859/200000),(20257/50000)), ((153753/1000000),(44287/100000)), ((784363/1000000),(436517/500000)), ((69827/125000),(172269/200000)), ((784363/1000000),(436517/500000)), ((341511/500000),(172269/200000)), ((152393/1000000),(176181/500000)), ((94519/250000),(76363/125000)), ((407367/1000000),(604761/1000000)), ((345701/1000000),(295829/500000)), ((184767/200000),1), ((25859/200000),(432223/1000000)), ((4059/20000),(232883/500000)), ((8631/10000),1)]
def cutGroup13 : List Cut := [⟨21,6,true,(152393/1000000)⟩, ⟨23,8,true,(407367/1000000)⟩, ⟨24,6,false,(176181/500000)⟩, ⟨25,3,false,(172269/200000)⟩, ⟨26,2,true,(784363/1000000)⟩, ⟨26,4,false,(436517/500000)⟩, ⟨36,0,true,(25859/200000)⟩, ⟨37,11,true,(25859/200000)⟩]
theorem cutCheck13 : refineBox coordinateFactors box12 cutGroup13 = some box13 := by
  decide +kernel

def cutGroup14 : List Cut := [⟨27,2,false,(2728/3125)⟩, ⟨27,3,true,(22423/40000)⟩, ⟨27,11,false,(86013/200000)⟩, ⟨28,4,false,(2728/3125)⟩, ⟨29,3,false,(861197/1000000)⟩, ⟨30,5,false,(861197/1000000)⟩]
theorem cutCheck14 : refineBox coordinateFactors box13 cutGroup14 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state74, e.Holds (areaVars W)) :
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
  have hbox := refineBox_sound hbox hf cutCheck14
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : BoundsRpmppp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hAFP hAEQ hAPS hBEQ hBFQ hBHP hBPS hCQS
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
  have hkept13 := retain_endpoints hstate12 retainChecked13
  have hstate13 := replayWithCorners_sound hs hx hr hkept13 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
  have hkept17 := retain_endpoints hstate16 retainChecked17
  have hstate17 := replayWithCorners_sound hs hx hr hkept17 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hkept21 := retain_endpoints hstate20 retainChecked21
  have hstate21 := replayWithCorners_sound hs hx hr hkept21 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hkept26 := retain_endpoints hstate25 retainChecked26
  have hstate26 := replayWithCorners_sound hs hx hr hkept26 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hkept30 := retain_endpoints hstate29 retainChecked30
  have hstate30 := replayWithCorners_sound hs hx hr hkept30 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hkept34 := retain_endpoints hstate33 retainChecked34
  have hstate34 := replayWithCorners_sound hs hx hr hkept34 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hkept38 := retain_endpoints hstate37 retainChecked38
  have hstate38 := replayWithCorners_sound hs hx hr hkept38 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hkept42 := retain_endpoints hstate41 retainChecked42
  have hstate42 := replayWithCorners_sound hs hx hr hkept42 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hkept47 := retain_endpoints hstate46 retainChecked47
  have hstate47 := replayWithCorners_sound hs hx hr hkept47 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hkept51 := retain_endpoints hstate50 retainChecked51
  have hstate51 := replayWithCorners_sound hs hx hr hkept51 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hkept56 := retain_endpoints hstate55 retainChecked56
  have hstate56 := replayWithCorners_sound hs hx hr hkept56 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hkept60 := retain_endpoints hstate59 retainChecked60
  have hstate60 := replayWithCorners_sound hs hx hr hkept60 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hkept65 := retain_endpoints hstate64 retainChecked65
  have hstate65 := replayWithCorners_sound hs hx hr hkept65 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hkept70 := retain_endpoints hstate69 retainChecked70
  have hstate70 := replayWithCorners_sound hs hx hr hkept70 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hkept73 := retain_endpoints hstate72 retainChecked73
  have hstate73 := replayWithCorners_sound hs hx hr hkept73 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  exact coordinate_bounds p hbox hs hstate74


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (6,4,0) false, Bracket.fact (7,8,9) true, Bracket.fact (6,8,1) true, Bracket.fact (6,8,9) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,5,6) true, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,5,7) false, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) true, Bracket.fact (0,4,7) false, Bracket.fact (0,6,9) true, Bracket.fact (2,4,7) true, Bracket.fact (2,5,7) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,7,9) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) true :: Bracket.fact (0,4,7) false :: Bracket.fact (0,6,9) true :: Bracket.fact (2,4,7) true :: Bracket.fact (2,5,7) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,7,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) true hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) false hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,9) true hAPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) true hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) false hCQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-5657639847/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,5,7) false) := by
    apply Bracket.fact_intro (0,5,7) false
    have hl := p.domain.abs_clearance (a := 0) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 7 true
            [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8])] ((9785584149/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,5,7) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-83574976377/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,7,9) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,4,6) true) := by
    apply Bracket.fact_intro (2,4,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 6 false
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((-148904205799/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,4,6) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,5,6) true) := by
    apply Bracket.fact_intro (2,5,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 6 false
            [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1])] ((-995237659/25000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,5,6) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-122525524779/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-60482361/312500000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-36127680981/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((1532800049/31250000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-432001/1000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-89801/500000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (3,5,7) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (3,6,9) false) := by
    apply Bracket.fact_intro (3,6,9) false
    have hl := p.domain.abs_clearance (a := 3) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 6 9 true
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((-4418133937/250000000000))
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
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-33736871419/250000000000))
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
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-3791798933/40000000000))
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
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-300480487247/1000000000000))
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
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-79656870647/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb16 := (Bracket.fact (5,7,8) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-90206301/1250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb17 := (Bracket.fact (6,8,9) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  let tb20 := (Bracket.fact (6,4,0) false) :: (Bracket.fact (7,8,9) true) :: (Bracket.fact (6,8,1) true) :: tb17
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨6, .hull 5, .central true, .hull 4, false, true⟩, ⟨0, .central false, .hull 4, .hull 5, false, false⟩]) ht17 (by rfl)
  exact ht20

def seeds : List Endpoint := [⟨689, false, (605108384181/1000000000000)⟩, ⟨159, false, (10618921489/50000000000)⟩, ⟨489, false, (118786883919/200000000000)⟩, ⟨458, false, (168397082069/1000000000000)⟩, ⟨457, false, (306752540763/1000000000000)⟩, ⟨389, false, (93136476369/200000000000)⟩, ⟨369, false, (70827090157/125000000000)⟩, ⟨139, false, (148709384933/250000000000)⟩, ⟨359, false, (67001/100000)⟩, ⟨358, false, (215637/1000000)⟩, ⟨356, false, (720567/1000000)⟩, ⟨134, false, (861197/1000000)⟩, ⟨345, false, (215637/1000000)⟩, ⟨259, false, (67001/100000)⟩, ⟨125, false, (81326221773/100000000000)⟩, ⟨124, false, (861197/1000000)⟩, ⟨123, false, (619378910779/1000000000000)⟩, ⟨235, false, (719207/1000000)⟩, ⟨89, false, (174141/200000)⟩, ⟨59, false, (11667621141/20000000000)⟩, ⟨58, false, (174141/200000)⟩, ⟨15, false, (124789291/195312500)⟩, ⟨48, false, (365951/500000)⟩, ⟨39, false, (82031185177/100000000000)⟩, ⟨13, false, (124789291/195312500)⟩, ⟨35, false, (2728/3125)⟩, ⟨34, false, (627546499/781250000)⟩, ⟨29, false, (1412956517/3125000000)⟩, ⟨25, false, (3085583313/5000000000)⟩, ⟨24, false, (60711396359/100000000000)⟩, ⟨23, false, (14568976199/50000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨578, true, (79656870647/500000000000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (466395058421/1000000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (60845660017/500000000000)⟩, ⟨145, true, (138803/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (318597/1000000)⟩, ⟨135, true, (784363/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (900204167/1562500000)⟩, ⟨345, true, (397/3125)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨258, true, (5919966883/20000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (279/1000)⟩, ⟨125, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (18673778227/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (32277576867/250000000000)⟩, ⟨235, true, (341493/1000000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨58, true, (5277939601/10000000000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (153703501/781250000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (4777889853/40000000000)⟩, ⟨37, true, (5657639847/50000000000)⟩, ⟨35, true, (784363/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (4777889853/40000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (6,8,9) true (605108384181/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 true
              [(1,[10, 13]), (-1,[7, 10]), (-1,[6, 13]), (-1,[11, 12]), (1,[6, 11]), (1,[7, 12])] ((605108384181/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,9) false (10618921489/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 9 false
              [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12])] ((10618921489/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,8,9) false (118786883919/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((118786883919/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,8) true (168397082069/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 8 true
              [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), (1,[]), (1,[3, 10])] ((168397082069/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,7) true (306752540763/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 7 true
              [(1,[4, 9]), (-1,[3, 4]), (-1,[9]), (-1,[8]), (1,[]), (1,[3, 8])] ((306752540763/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (93136476369/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((93136476369/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,6,9) false (70827090157/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 6 9 false
              [(-1,[6, 13]), (1,[2, 13]), (1,[7, 12]), (-1,[2, 7])] ((70827090157/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (148709384933/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((148709384933/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (67001/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((67001/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (215637/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((215637/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,6) true (720567/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 true
              [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2])] ((720567/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (861197/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((861197/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (215637/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((215637/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (67001/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((67001/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (81326221773/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((81326221773/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (861197/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((861197/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (619378910779/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((619378910779/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (719207/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((719207/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (174141/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((174141/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (11667621141/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((11667621141/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (174141/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((174141/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (124789291/195312500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((124789291/195312500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (365951/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((365951/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (82031185177/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((82031185177/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (124789291/195312500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((124789291/195312500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (2728/3125) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((2728/3125))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (627546499/781250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((627546499/781250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (1412956517/3125000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((1412956517/3125000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (3085583313/5000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((3085583313/5000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (60711396359/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((60711396359/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,3) true (14568976199/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 3 true
              [(-1,[0, 1]), (1,[0, 2])] ((14568976199/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,7,8) true (79656870647/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
              [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-79656870647/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (466395058421/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-466395058421/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (60845660017/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-60845660017/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,1) true (138803/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-138803/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,9) true (318597/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 9 false
              [(-1,[4, 13]), (1,[2, 13]), (1,[12]), (-1,[2])] ((-318597/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,5,1) true (784363/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-784363/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (900204167/1562500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-900204167/1562500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (397/3125) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-397/3125))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,8) false (5919966883/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 8 true
              [(1,[4, 11]), (-1,[1, 11]), (-1,[10]), (1,[1])] ((-5919966883/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,5) true (18673778227/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-18673778227/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,3,6) true (32277576867/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 6 false
              [(-1,[2, 7]), (1,[1, 7])] ((-32277576867/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,3,5) true (341493/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 false
              [(-1,[2]), (1,[1])] ((-341493/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (5277939601/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-5277939601/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (153703501/781250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-153703501/781250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,8) true (4777889853/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 false
              [(-1,[2, 11]), (1,[0, 2]), (-1,[0, 10])] ((-4777889853/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,7) true (5657639847/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
              [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-5657639847/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (784363/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-784363/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,8) true (4777889853/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 false
              [(-1,[1, 11]), (1,[0, 1]), (-1,[0, 10])] ((-4777889853/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,5,1)]), (-1,[(5,6,7)]), (-1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C0

namespace C1
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.fan (5,6,8) 7
def clause : Clause := [[(1,[568]), (-1,[567]), (-1,[678]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨0,2,3,5,9⟩
def clause : Clause := [[(-1,[23, 59]), (1,[25, 39]), (-1,[29, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨0,3,4,5,7⟩
def clause : Clause := [[(1,[34, 57]), (-1,[35, 47]), (-1,[37, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨0,3,5,6,9⟩
def clause : Clause := [[(-1,[35, 69]), (1,[36, 59]), (-1,[39, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨0,5,6,8,9⟩
def clause : Clause := [[(-1,[56, 89]), (-1,[58, 69]), (1,[59, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨2,4,5,1,7⟩
def clause : Clause := [[(-1,[245, 127]), (-1,[124, 257]), (1,[247, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨3,0,5,1,8⟩
def clause : Clause := [[(1,[35, 138]), (-1,[13, 358]), (-1,[38, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨3,0,5,8,9⟩
def clause : Clause := [[(1,[35, 389]), (-1,[38, 359]), (-1,[39, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨3,2,4,5,8⟩
def clause : Clause := [[(1,[234, 358]), (-1,[235, 348]), (-1,[238, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨5,3,4,8,9⟩
def clause : Clause := [[(1,[345, 589]), (-1,[358, 459]), (-1,[359, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨1,2,3,5,6⟩
def clause : Clause := [[(1,[123, 156]), (-1,[125, 136]), (-1,[126, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨1,2,3,5,9⟩
def clause : Clause := [[(-1,[123, 159]), (1,[125, 139]), (-1,[129, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(1,[134, 157]), (-1,[135, 147]), (-1,[137, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨6,0,4,5,7⟩
def clause : Clause := [[(1,[46, 567]), (-1,[56, 467]), (-1,[67, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨7,0,2,4,1⟩
def clause : Clause := [[(1,[27, 147]), (-1,[47, 127]), (-1,[17, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨8,0,6,7,9⟩
def clause : Clause := [[(-1,[68, 789]), (1,[78, 689]), (-1,[89, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 0 4 2 5 1 7
def clause : Clause := [[(-1,[125, 47]), (1,[157, 24]), (-1,[127, 45]), (-1,[257, 14])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 0 4 5 1 6 7
def clause : Clause := [[(-1,[156, 47]), (-1,[167, 45]), (1,[567, 14]), (-1,[157, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 0 4 5 6 7 8
def clause : Clause := [[(1,[567, 48]), (-1,[678, 45]), (-1,[578, 46]), (-1,[568, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 0 5 2 3 1 6
def clause : Clause := [[(-1,[123, 56]), (-1,[136, 25]), (-1,[126, 35]), (1,[236, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 0 5 2 1 6 7
def clause : Clause := [[(-1,[126, 57]), (-1,[167, 25]), (1,[267, 15]), (-1,[127, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 0 6 2 4 5 1
def clause : Clause := [[(-1,[245, 16]), (-1,[145, 26]), (1,[125, 46]), (-1,[124, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 0 7 2 4 5 1
def clause : Clause := [[(-1,[245, 17]), (-1,[145, 27]), (-1,[125, 47]), (1,[124, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 2 5 0 3 1 7
def clause : Clause := [[(-1,[13, 257]), (-1,[137, 25]), (-1,[17, 235]), (1,[37, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 2 5 0 4 1 7
def clause : Clause := [[(-1,[14, 257]), (1,[147, 25]), (-1,[17, 245]), (-1,[47, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 2 5 0 4 7 8
def clause : Clause := [[(-1,[47, 258]), (1,[478, 25]), (-1,[78, 245]), (-1,[48, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 2 5 3 4 1 7
def clause : Clause := [[(-1,[134, 257]), (-1,[147, 235]), (-1,[137, 245]), (1,[347, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 3 1 0 5 6 9
def clause : Clause := [[(-1,[56, 139]), (1,[569, 13]), (-1,[69, 135]), (-1,[59, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 3 1 0 6 7 9
def clause : Clause := [[(-1,[67, 139]), (1,[679, 13]), (-1,[79, 136]), (-1,[69, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 3 1 4 5 6 7
def clause : Clause := [[(-1,[456, 137]), (1,[567, 134]), (-1,[467, 135]), (-1,[457, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 3 9 0 6 7 8
def clause : Clause := [[(-1,[67, 389]), (-1,[678, 39]), (1,[78, 369]), (-1,[68, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 6 7 0 3 5 8
def clause : Clause := [[(-1,[35, 678]), (-1,[358, 67]), (1,[58, 367]), (-1,[38, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,2,4,7)
def clause : Clause := [[(1,[24]), (-1,[47]), (-1,[27]), (-1,[247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,3,4,7)
def clause : Clause := [[(1,[34]), (-1,[47]), (-1,[37]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (-1,[78]), (1,[48]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (0,5,1,6)
def clause : Clause := [[(1,[15]), (-1,[16]), (-1,[56]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (0,5,6,9)
def clause : Clause := [[(-1,[56]), (-1,[69]), (1,[59]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (1,[79]), (-1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (3,5,1,6)
def clause : Clause := [[(-1,[135]), (-1,[136]), (1,[356]), (1,[156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (3,6,7,9)
def clause : Clause := [[(-1,[367]), (-1,[379]), (1,[369]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.supportPent (5,6,0,7,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C52

namespace C53
def terms : SignedPoly := [((-10137/20000),[]), (1,[(9,0,3)]), (1,[(0,6,7)]), (1,[(3,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C53

namespace C54
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,1)]), (-1,[(4,6,7)]), (-1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C54

namespace C55
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (0,2,9) 6
def clause : Clause := [[(1,[29]), (-1,[26]), (-1,[269]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (0,3,4) 7
def clause : Clause := [[(1,[34]), (-1,[37]), (-1,[347]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (0,4,1) 6
def clause : Clause := [[(1,[14]), (-1,[46]), (-1,[146]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (2,5,6) 7
def clause : Clause := [[(1,[256]), (-1,[257]), (-1,[567]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (4,6,8) 7
def clause : Clause := [[(1,[468]), (-1,[467]), (-1,[678]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨0,2,5,6,9⟩
def clause : Clause := [[(-1,[25, 69]), (1,[26, 59]), (-1,[29, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨3,2,5,1,8⟩
def clause : Clause := [[(1,[235, 138]), (-1,[123, 358]), (-1,[238, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 0 5 3 6 7 8
def clause : Clause := [[(1,[367, 58]), (-1,[678, 35]), (-1,[378, 56]), (-1,[368, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.six 0 5 3 6 7 9
def clause : Clause := [[(-1,[367, 59]), (1,[679, 35]), (-1,[379, 56]), (-1,[369, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.six 2 5 0 3 4 7
def clause : Clause := [[(-1,[34, 257]), (1,[347, 25]), (-1,[47, 235]), (-1,[37, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 2 5 4 6 7 8
def clause : Clause := [[(-1,[467, 258]), (-1,[678, 245]), (1,[478, 256]), (-1,[468, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.affine (0,3,5,9)
def clause : Clause := [[(-1,[35]), (-1,[59]), (1,[39]), (1,[359])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.affine (2,3,5,1)
def clause : Clause := [[(1,[235]), (1,[125]), (-1,[123]), (-1,[135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.affine (2,5,6,7)
def clause : Clause := [[(1,[256]), (-1,[267]), (-1,[257]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(1,[346]), (-1,[367]), (-1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.affine (4,6,7,8)
def clause : Clause := [[(-1,[467]), (-1,[478]), (1,[468]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.supportPent (9,5,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C73

namespace C74
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (3,4,6) 7
def clause : Clause := [[(1,[346]), (-1,[347]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨5,4,6,8,9⟩
def clause : Clause := [[(1,[456, 589]), (-1,[458, 569]), (-1,[459, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨1,2,5,6,7⟩
def clause : Clause := [[(-1,[125, 167]), (-1,[126, 157]), (1,[127, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨1,2,6,7,9⟩
def clause : Clause := [[(-1,[126, 179]), (1,[127, 169]), (-1,[129, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨7,0,2,5,1⟩
def clause : Clause := [[(1,[27, 157]), (-1,[57, 127]), (-1,[17, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨7,2,5,1,6⟩
def clause : Clause := [[(-1,[257, 167]), (-1,[127, 567]), (1,[267, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 0 5 3 7 8 9
def clause : Clause := [[(-1,[378, 59]), (1,[789, 35]), (-1,[389, 57]), (-1,[379, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 2 5 3 4 6 7
def clause : Clause := [[(-1,[346, 257]), (-1,[467, 235]), (-1,[367, 245]), (1,[347, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 3 9 5 6 7 8
def clause : Clause := [[(-1,[567, 389]), (-1,[678, 359]), (1,[578, 369]), (-1,[568, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(-1,[45]), (1,[57]), (-1,[47]), (1,[457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(-1,[245]), (-1,[257]), (1,[247]), (1,[457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.affine (2,1,6,9)
def clause : Clause := [[(-1,[126]), (-1,[269]), (1,[129]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [[(-1,[567]), (-1,[578]), (1,[568]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C90

namespace C91
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨5,0,4,8,9⟩
def clause : Clause := [[(1,[45, 589]), (-1,[58, 459]), (-1,[59, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨1,2,4,6,7⟩
def clause : Clause := [[(-1,[124, 167]), (-1,[126, 147]), (1,[127, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨6,2,3,5,1⟩
def clause : Clause := [[(1,[236, 156]), (-1,[256, 136]), (-1,[126, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨6,2,5,1,7⟩
def clause : Clause := [[(-1,[256, 167]), (-1,[126, 567]), (1,[267, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.six 2 5 4 1 6 7
def clause : Clause := [[(-1,[146, 257]), (-1,[167, 245]), (-1,[467, 125]), (1,[147, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.affine (0,2,3,5)
def clause : Clause := [[(1,[23]), (1,[35]), (-1,[25]), (-1,[235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.plucker ⟨7,0,4,5,1⟩
def clause : Clause := [[(-1,[47, 157]), (1,[57, 147]), (-1,[17, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.plucker ⟨7,2,4,5,1⟩
def clause : Clause := [[(1,[247, 157]), (-1,[257, 147]), (-1,[127, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.fan (0,5,1) 6
def clause : Clause := [[(1,[15]), (-1,[56]), (-1,[156]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.fan (2,4,6) 7
def clause : Clause := [[(1,[246]), (-1,[247]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.plucker ⟨5,0,4,1,7⟩
def clause : Clause := [[(1,[45, 157]), (-1,[15, 457]), (-1,[57, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.plucker ⟨6,0,2,5,9⟩
def clause : Clause := [[(1,[26, 569]), (-1,[56, 269]), (-1,[69, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.plucker ⟨6,0,2,1,7⟩
def clause : Clause := [[(-1,[26, 167]), (1,[16, 267]), (-1,[67, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.plucker ⟨6,2,4,1,7⟩
def clause : Clause := [[(-1,[246, 167]), (-1,[126, 467]), (1,[267, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.plucker ⟨7,2,4,5,6⟩
def clause : Clause := [[(1,[247, 567]), (-1,[257, 467]), (-1,[267, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.plucker ⟨7,2,4,1,6⟩
def clause : Clause := [[(-1,[247, 167]), (-1,[127, 467]), (1,[267, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.six 2 5 0 3 6 7
def clause : Clause := [[(-1,[36, 257]), (-1,[367, 25]), (-1,[67, 235]), (1,[37, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(-1,[15]), (1,[17]), (-1,[57]), (1,[157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(-1,[56]), (1,[67]), (-1,[57]), (1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(1,[246]), (-1,[267]), (-1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨signed_clause hs C0.terms (by
      have hS := p.triangle_spread (i := 1) (j := 5) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 5) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 5) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 5)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 2) (W 5) (W 1) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 5) := Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C0.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 5) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,6,0,7,4) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C53.terms (by
      have hS := p.triangle_spread (i := 6) (j := 0) (k := 2) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 9) (b := 0) (c := 3) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 0) (c := 3) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 3)| ≤ sarea (W 9) (W 0) (W 3) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C53.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 3) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C54.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 2) (W 4) (W 1) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 4) := Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C54.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (9,5,4,8,3) false (by decide +kernel) (by decide +kernel),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel false (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel false (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel false (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel false (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [14, 34], ⟨567, false, (213413/1000000)⟩⟩, ⟨.polynomial 1, [24, 70, 47], ⟨36, false, (56039/125000)⟩⟩, ⟨.polynomial 2, [67, 59, 50], ⟨123, true, (31511/100000)⟩⟩, ⟨.polynomial 3, [17, 63, 60], ⟨156, false, (441263/1000000)⟩⟩, ⟨.polynomial 4, [18, 63, 60], ⟨157, false, (441263/1000000)⟩⟩, ⟨.polynomial 5, [41, 40, 37], ⟨568, true, (345313/1000000)⟩⟩, ⟨.polynomial 6, [93, 79, 89, 88, 29], ⟨25, true, (298403/1000000)⟩⟩, ⟨.polynomial 7, [89, 83, 88, 85, 33], ⟨57, true, (59263/500000)⟩⟩]
def state0 : List Endpoint := [⟨57, true, (59263/500000)⟩, ⟨25, true, (298403/1000000)⟩, ⟨568, true, (345313/1000000)⟩, ⟨157, false, (441263/1000000)⟩, ⟨156, false, (441263/1000000)⟩, ⟨123, true, (31511/100000)⟩, ⟨36, false, (56039/125000)⟩, ⟨567, false, (213413/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [90, 77, 87, 83, 27], ⟨36, true, (117837/500000)⟩⟩, ⟨.polynomial 8, [91, 78, 88, 84, 7], ⟨59, true, (153339/500000)⟩⟩, ⟨.polynomial 9, [85, 77, 84, 79, 29], ⟨68, true, (48693/250000)⟩⟩, ⟨.polynomial 10, [74, 67, 73, 70, 25], ⟨247, true, (2241/15625)⟩⟩, ⟨.polynomial 11, [94, 63, 92, 65, 38], ⟨358, true, (109703/1000000)⟩⟩, ⟨.polynomial 12, [95, 61, 4, 63, 23], ⟨13, true, (357773/1000000)⟩⟩, ⟨.polynomial 13, [0, 1, 94, 64, 39], ⟨138, true, (30457/200000)⟩⟩, ⟨.polynomial 14, [95, 64, 94, 2, 40], ⟨389, true, (130807/1000000)⟩⟩]
def state1 : List Endpoint := [⟨389, true, (130807/1000000)⟩, ⟨138, true, (30457/200000)⟩, ⟨13, true, (357773/1000000)⟩, ⟨358, true, (109703/1000000)⟩, ⟨247, true, (2241/15625)⟩, ⟨68, true, (48693/250000)⟩, ⟨59, true, (153339/500000)⟩, ⟨36, true, (117837/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [82, 67, 80, 69, 25], ⟨234, true, (202069/1000000)⟩⟩, ⟨.polynomial 16, [4, 57, 66, 58, 29], ⟨589, true, (184717/1000000)⟩⟩, ⟨.polynomial 17, [79, 66, 75, 68, 34], ⟨156, true, (27747/125000)⟩⟩, ⟨.polynomial 18, [16, 56, 74, 69, 33], ⟨139, true, (305119/1000000)⟩⟩, ⟨.polynomial 19, [31, 15, 67, 64, 70], ⟨147, false, (468031/1000000)⟩⟩, ⟨.polynomial 20, [96, 60, 91, 64, 20], ⟨46, true, (93557/1000000)⟩⟩, ⟨.polynomial 21, [98, 78, 93, 10, 1], ⟨27, true, (28187/200000)⟩⟩, ⟨.polynomial 22, [12, 54, 90, 55, 23], ⟨78, true, (34149/250000)⟩⟩]
def state2 : List Endpoint := [⟨78, true, (34149/250000)⟩, ⟨27, true, (28187/200000)⟩, ⟨46, true, (93557/1000000)⟩, ⟨147, false, (468031/1000000)⟩, ⟨139, true, (305119/1000000)⟩, ⟨156, true, (27747/125000)⟩, ⟨589, true, (184717/1000000)⟩, ⟨234, true, (202069/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [85, 100, 80, 102, 83, 101, 53], ⟨157, true, (11973/50000)⟩⟩, ⟨.polynomial 24, [6, 101, 59, 103, 0, 3, 24], ⟨14, true, (287441/1000000)⟩⟩, ⟨.polynomial 25, [58, 104, 61, 4, 20, 102, 25], ⟨48, true, (306053/1000000)⟩⟩, ⟨.polynomial 26, [24, 102, 75, 20, 84, 109, 48], ⟨236, true, (203471/1000000)⟩⟩, ⟨.polynomial 27, [85, 20, 62, 21, 84, 103, 49], ⟨267, true, (101297/1000000)⟩⟩, ⟨.polynomial 28, [92, 101, 73, 114, 91, 104, 43], ⟨46, true, (29147/250000)⟩⟩, ⟨.polynomial 29, [93, 101, 74, 7, 91, 106, 45], ⟨57, true, (39539/250000)⟩⟩, ⟨.polynomial 30, [17, 90, 78, 24, 102, 97, 45], ⟨37, true, (19219/100000)⟩⟩]
def state3 : List Endpoint := [⟨37, true, (19219/100000)⟩, ⟨57, true, (39539/250000)⟩, ⟨46, true, (29147/250000)⟩, ⟨267, true, (101297/1000000)⟩, ⟨236, true, (203471/1000000)⟩, ⟨48, true, (306053/1000000)⟩, ⟨14, true, (287441/1000000)⟩, ⟨157, true, (11973/50000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [6, 91, 103, 95, 108, 93, 60], ⟨147, true, (29041/125000)⟩⟩, ⟨.polynomial 32, [109, 91, 9, 96, 6, 92, 61], ⟨478, true, (132063/1000000)⟩⟩, ⟨.polynomial 33, [86, 93, 1, 100, 81, 97, 48], ⟨347, true, (23099/125000)⟩⟩, ⟨.polynomial 34, [110, 15, 104, 85, 25, 83, 59], ⟨569, true, (101611/500000)⟩⟩, ⟨.polynomial 35, [106, 16, 104, 84, 105, 83, 60], ⟨679, true, (98559/1000000)⟩⟩, ⟨.polynomial 36, [80, 84, 76, 87, 79, 85, 48], ⟨567, true, (107887/1000000)⟩⟩, ⟨.polynomial 37, [108, 22, 70, 117, 27, 83, 44], ⟨78, true, (33469/200000)⟩⟩, ⟨.polynomial 38, [121, 71, 26, 109, 119, 1, 59], ⟨367, true, (22059/200000)⟩⟩]
def state4 : List Endpoint := [⟨367, true, (22059/200000)⟩, ⟨78, true, (33469/200000)⟩, ⟨567, true, (107887/1000000)⟩, ⟨679, true, (98559/1000000)⟩, ⟨569, true, (101611/500000)⟩, ⟨347, true, (23099/125000)⟩, ⟨478, true, (132063/1000000)⟩, ⟨147, true, (29041/125000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨367, true, (22059/200000)⟩, ⟨78, true, (33469/200000)⟩, ⟨679, true, (98559/1000000)⟩, ⟨569, true, (101611/500000)⟩, ⟨347, true, (23099/125000)⟩, ⟨478, true, (132063/1000000)⟩, ⟨147, true, (29041/125000)⟩, ⟨37, true, (19219/100000)⟩, ⟨57, true, (39539/250000)⟩, ⟨46, true, (29147/250000)⟩, ⟨267, true, (101297/1000000)⟩, ⟨236, true, (203471/1000000)⟩, ⟨27, true, (28187/200000)⟩, ⟨156, true, (27747/125000)⟩, ⟨589, true, (184717/1000000)⟩, ⟨234, true, (202069/1000000)⟩, ⟨389, true, (130807/1000000)⟩, ⟨138, true, (30457/200000)⟩, ⟨358, true, (109703/1000000)⟩, ⟨247, true, (2241/15625)⟩, ⟨68, true, (48693/250000)⟩, ⟨36, true, (117837/500000)⟩, ⟨156, false, (441263/1000000)⟩, ⟨567, false, (213413/1000000)⟩, ⟨159, false, (10618921489/50000000000)⟩, ⟨489, false, (118786883919/200000000000)⟩, ⟨458, false, (168397082069/1000000000000)⟩, ⟨457, false, (306752540763/1000000000000)⟩, ⟨389, false, (93136476369/200000000000)⟩, ⟨139, false, (148709384933/250000000000)⟩, ⟨359, false, (67001/100000)⟩, ⟨134, false, (861197/1000000)⟩, ⟨259, false, (67001/100000)⟩, ⟨125, false, (81326221773/100000000000)⟩, ⟨124, false, (861197/1000000)⟩, ⟨123, false, (619378910779/1000000000000)⟩, ⟨235, false, (719207/1000000)⟩, ⟨89, false, (174141/200000)⟩, ⟨59, false, (11667621141/20000000000)⟩, ⟨58, false, (174141/200000)⟩, ⟨15, false, (124789291/195312500)⟩, ⟨48, false, (365951/500000)⟩, ⟨39, false, (82031185177/100000000000)⟩, ⟨13, false, (124789291/195312500)⟩, ⟨35, false, (2728/3125)⟩, ⟨34, false, (627546499/781250000)⟩, ⟨29, false, (1412956517/3125000000)⟩, ⟨25, false, (3085583313/5000000000)⟩, ⟨24, false, (60711396359/100000000000)⟩, ⟨23, false, (14568976199/50000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (466395058421/1000000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (138803/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (318597/1000000)⟩, ⟨135, true, (784363/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (900204167/1562500000)⟩, ⟨345, true, (397/3125)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨258, true, (5919966883/20000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (18673778227/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (341493/1000000)⟩, ⟨89, true, (347/500)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (153703501/781250000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (4777889853/40000000000)⟩, ⟨35, true, (784363/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (4777889853/40000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 17, 21, 22, 23, 24, 25, 27, 28, 29, 31, 36, 39, 41, 42, 43, 44, 45, 47, 48, 51, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 72, 73, 74, 77, 78, 80, 81, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 101, 102, 103, 104, 106, 107, 109, 110, 111, 112, 115, 116, 118, 119, 120, 122, 123, 124, 125, 126] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [12, 82, 19], ⟨24, true, (377359/1000000)⟩⟩, ⟨.polynomial 40, [13, 9, 71], ⟨25, true, (392091/1000000)⟩⟩, ⟨.polynomial 41, [9, 84, 6], ⟨34, true, (234991/500000)⟩⟩, ⟨.polynomial 42, [24, 45, 80], ⟨369, false, (245819/500000)⟩⟩, ⟨.polynomial 43, [86, 5, 9], ⟨48, true, (49051/125000)⟩⟩, ⟨.polynomial 44, [86, 85, 18], ⟨15, true, (50997/125000)⟩⟩, ⟨.polynomial 45, [87, 83, 9], ⟨59, true, (194611/500000)⟩⟩, ⟨.polynomial 46, [85, 84, 9], ⟨79, true, (284559/1000000)⟩⟩]
def state5 : List Endpoint := [⟨79, true, (284559/1000000)⟩, ⟨59, true, (194611/500000)⟩, ⟨15, true, (50997/125000)⟩, ⟨48, true, (49051/125000)⟩, ⟨369, false, (245819/500000)⟩, ⟨34, true, (234991/500000)⟩, ⟨25, true, (392091/1000000)⟩, ⟨24, true, (377359/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 47, [19, 76, 68], ⟨123, true, (389471/1000000)⟩⟩, ⟨.polynomial 48, [42, 77, 22], ⟨256, false, (498287/1000000)⟩⟩, ⟨.polynomial 49, [78, 20, 62], ⟨127, true, (287297/1000000)⟩⟩, ⟨.polynomial 50, [73, 71, 33], ⟨356, true, (4361/10000)⟩⟩, ⟨.polynomial 51, [12, 70, 14], ⟨369, true, (150927/500000)⟩⟩, ⟨.polynomial 52, [36, 40], ⟨456, false, (304813/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,1, false⟩, [62, 33, 96, 26, 8, 85, 71], ⟨157, true, (287439/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [62, 85, 23, 27, 12, 30, 80], ⟨347, true, (3959/20000)⟩⟩]
def state6 : List Endpoint := [⟨347, true, (3959/20000)⟩, ⟨157, true, (287439/1000000)⟩, ⟨456, false, (304813/1000000)⟩, ⟨369, true, (150927/500000)⟩, ⟨356, true, (4361/10000)⟩, ⟨127, true, (287297/1000000)⟩, ⟨256, false, (498287/1000000)⟩, ⟨123, true, (389471/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [63, 86, 24, 28, 102, 91], ⟨357, true, (102861/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 4,5, false⟩, [63, 83, 94, 106, 100, 90, 72], ⟨456, true, (66809/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,6, false⟩, [63, 2, 100, 25, 99, 6, 0], ⟨567, true, (142441/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [63, 2, 27, 26, 14, 82, 75], ⟨478, true, (81779/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [63, 80, 100, 41, 103, 85, 77], ⟨456, true, (35381/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [63, 79, 13, 28, 104, 86, 76], ⟨457, true, (116569/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 8,9, false⟩, [64, 80, 14, 29, 98, 38], ⟨789, true, (24811/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 3,8, false⟩, [63, 36, 103, 104, 108, 41, 40], ⟨368, true, (59643/500000)⟩⟩]
def state7 : List Endpoint := [⟨368, true, (59643/500000)⟩, ⟨789, true, (24811/200000)⟩, ⟨457, true, (116569/1000000)⟩, ⟨456, true, (35381/250000)⟩, ⟨478, true, (81779/500000)⟩, ⟨567, true, (142441/1000000)⟩, ⟨456, true, (66809/500000)⟩, ⟨357, true, (102861/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [64, 37, 104, 105, 106, 2, 30], ⟨467, true, (11671/100000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,2, false⟩, [63, 28, 102, 106, 23, 112], ⟨26, true, (53491/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 3,5, true⟩, [64, 29, 103, 107, 70, 56], ⟨356, false, (175361/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 4,8, false⟩, [65, 30, 104, 108, 68, 53, 52], ⟨468, false, (620077/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 8,9, true⟩, [66, 31, 105, 109, 65, 42], ⟨689, false, (563651/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,1, false⟩, [62, 14, 18, 99, 62], ⟨127, false, (54103/125000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [63, 15, 19, 100, 45, 95, 94], ⟨347, true, (204913/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,8, false⟩, [64, 16, 20, 101, 105, 49, 48], ⟨378, true, (1321/12500)⟩⟩]
def state8 : List Endpoint := [⟨378, true, (1321/12500)⟩, ⟨347, true, (204913/1000000)⟩, ⟨127, false, (54103/125000)⟩, ⟨689, false, (563651/1000000)⟩, ⟨468, false, (620077/1000000)⟩, ⟨356, false, (175361/250000)⟩, ⟨26, true, (53491/500000)⟩, ⟨467, true, (11671/100000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 4,1, true⟩, [65, 17, 21, 102, 66, 89], ⟨147, false, (409451/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 1,9, true⟩, [23, 14, 43, 103, 100, 86, 84], ⟨179, true, (14617/100000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,1, false⟩, [4, 86, 44, 102, 106, 40], ⟨146, true, (99519/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 5,8, true⟩, [64, 1, 93, 94, 53, 89, 49], ⟨578, true, (88599/500000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,2, false⟩, [8, 86, 16, 11, 35, 10, 124], ⟨27, true, (149879/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 4,5, true⟩, [9, 87, 17, 12, 23, 63], ⟨457, false, (233421/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,3, false⟩, [9, 15, 40, 88, 59, 123, 122], ⟨37, true, (119913/500000)⟩⟩, ⟨.polynomial 53, [117, 39], ⟨39, true, (142029/200000)⟩⟩]
def state9 : List Endpoint := [⟨39, true, (142029/200000)⟩, ⟨37, true, (119913/500000)⟩, ⟨457, false, (233421/1000000)⟩, ⟨27, true, (149879/1000000)⟩, ⟨578, true, (88599/500000)⟩, ⟨146, true, (99519/500000)⟩, ⟨179, true, (14617/100000)⟩, ⟨147, false, (409451/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨39, true, (142029/200000)⟩, ⟨37, true, (119913/500000)⟩, ⟨457, false, (233421/1000000)⟩, ⟨27, true, (149879/1000000)⟩, ⟨578, true, (88599/500000)⟩, ⟨146, true, (99519/500000)⟩, ⟨179, true, (14617/100000)⟩, ⟨147, false, (409451/1000000)⟩, ⟨378, true, (1321/12500)⟩, ⟨347, true, (204913/1000000)⟩, ⟨468, false, (620077/1000000)⟩, ⟨356, false, (175361/250000)⟩, ⟨26, true, (53491/500000)⟩, ⟨467, true, (11671/100000)⟩, ⟨368, true, (59643/500000)⟩, ⟨456, true, (35381/250000)⟩, ⟨478, true, (81779/500000)⟩, ⟨567, true, (142441/1000000)⟩, ⟨369, true, (150927/500000)⟩, ⟨127, true, (287297/1000000)⟩, ⟨256, false, (498287/1000000)⟩, ⟨123, true, (389471/1000000)⟩, ⟨59, true, (194611/500000)⟩, ⟨369, false, (245819/500000)⟩, ⟨57, true, (39539/250000)⟩, ⟨46, true, (29147/250000)⟩, ⟨267, true, (101297/1000000)⟩, ⟨234, true, (202069/1000000)⟩, ⟨358, true, (109703/1000000)⟩, ⟨68, true, (48693/250000)⟩, ⟨567, false, (213413/1000000)⟩, ⟨159, false, (10618921489/50000000000)⟩, ⟨458, false, (168397082069/1000000000000)⟩, ⟨389, false, (93136476369/200000000000)⟩, ⟨134, false, (861197/1000000)⟩, ⟨259, false, (67001/100000)⟩, ⟨125, false, (81326221773/100000000000)⟩, ⟨124, false, (861197/1000000)⟩, ⟨123, false, (619378910779/1000000000000)⟩, ⟨235, false, (719207/1000000)⟩, ⟨89, false, (174141/200000)⟩, ⟨59, false, (11667621141/20000000000)⟩, ⟨58, false, (174141/200000)⟩, ⟨15, false, (124789291/195312500)⟩, ⟨39, false, (82031185177/100000000000)⟩, ⟨13, false, (124789291/195312500)⟩, ⟨35, false, (2728/3125)⟩, ⟨34, false, (627546499/781250000)⟩, ⟨25, false, (3085583313/5000000000)⟩, ⟨24, false, (60711396359/100000000000)⟩, ⟨23, false, (14568976199/50000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (138803/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (318597/1000000)⟩, ⟨135, true, (784363/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (397/3125)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨258, true, (5919966883/20000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨245, true, (18673778227/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (341493/1000000)⟩, ⟨89, true, (347/500)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (153703501/781250000)⟩, ⟨38, true, (4777889853/40000000000)⟩, ⟨35, true, (784363/1000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 19, 20, 21, 27, 29, 30, 31, 33, 36, 48, 49, 50, 55, 58, 60, 63, 64, 66, 68, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 107, 108, 109, 110, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 125, 126, 130] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.polynomial 54, [13, 53], ⟨124, true, (8957/12500)⟩⟩, ⟨.polynomial 0, [18, 54], ⟨125, true, (742291/1000000)⟩⟩, ⟨.polynomial 55, [5, 26, 71], ⟨25, true, (80207/200000)⟩⟩, ⟨.polynomial 56, [15, 77, 68], ⟨29, true, (146491/500000)⟩⟩, ⟨.polynomial 57, [5, 83, 13], ⟨34, true, (537739/1000000)⟩⟩, ⟨.polynomial 58, [30, 82, 10], ⟨14, true, (204313/500000)⟩⟩, ⟨.polynomial 59, [75, 32, 23], ⟨256, true, (168369/500000)⟩⟩, ⟨.polynomial 60, [66, 65, 13], ⟨139, true, (33217/100000)⟩⟩]
def state10 : List Endpoint := [⟨139, true, (33217/100000)⟩, ⟨256, true, (168369/500000)⟩, ⟨14, true, (204313/500000)⟩, ⟨34, true, (537739/1000000)⟩, ⟨29, true, (146491/500000)⟩, ⟨25, true, (80207/200000)⟩, ⟨125, true, (742291/1000000)⟩, ⟨124, true, (8957/12500)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 61, [21, 24, 59], ⟨468, true, (93317/250000)⟩⟩, ⟨.polynomial 5, [26, 13, 60], ⟨568, true, (412639/1000000)⟩⟩, ⟨.polynomial 62, [7, 84, 6, 88, 51], ⟨26, true, (110637/1000000)⟩⟩, ⟨.polynomial 8, [93, 85, 11, 89, 52], ⟨36, true, (238247/1000000)⟩⟩, ⟨.polynomial 10, [82, 31, 11, 81, 48], ⟨247, true, (147909/1000000)⟩⟩, ⟨.polynomial 14, [94, 74, 13, 41, 59], ⟨389, true, (33209/250000)⟩⟩, ⟨.polynomial 63, [35, 42, 85, 76, 53], ⟨138, true, (2513/15625)⟩⟩, ⟨.polynomial 17, [13, 75, 82, 77, 53], ⟨156, true, (229227/1000000)⟩⟩]
def state11 : List Endpoint := [⟨156, true, (229227/1000000)⟩, ⟨138, true, (2513/15625)⟩, ⟨389, true, (33209/250000)⟩, ⟨247, true, (147909/1000000)⟩, ⟨36, true, (238247/1000000)⟩, ⟨26, true, (110637/1000000)⟩, ⟨568, true, (412639/1000000)⟩, ⟨468, true, (93317/250000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 21, [95, 35, 92, 3, 23], ⟨27, true, (166039/1000000)⟩⟩, ⟨.polynomial 26, [38, 95, 77, 14, 84, 99, 60], ⟨236, true, (114617/500000)⟩⟩, ⟨.polynomial 27, [85, 42, 71, 15, 37, 96, 61], ⟨267, true, (30803/250000)⟩⟩, ⟨.polynomial 64, [70, 101, 27, 97, 33, 43, 61], ⟨367, true, (29183/250000)⟩⟩, ⟨.polynomial 65, [0, 42, 78, 98, 38, 44, 66], ⟨679, true, (116641/1000000)⟩⟩, ⟨.polynomial 28, [91, 98, 78, 10, 20, 99, 57], ⟨46, true, (61089/500000)⟩⟩, ⟨.polynomial 29, [92, 98, 79, 5, 20, 101, 59], ⟨57, true, (167417/1000000)⟩⟩, ⟨.polynomial 66, [18, 92, 102, 95, 24, 93, 71], ⟨347, true, (205071/1000000)⟩⟩]
def state12 : List Endpoint := [⟨347, true, (205071/1000000)⟩, ⟨57, true, (167417/1000000)⟩, ⟨46, true, (61089/500000)⟩, ⟨679, true, (116641/1000000)⟩, ⟨367, true, (29183/250000)⟩, ⟨267, true, (30803/250000)⟩, ⟨236, true, (114617/500000)⟩, ⟨27, true, (166039/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 31, [18, 93, 100, 94, 103, 22, 72], ⟨147, true, (64467/250000)⟩⟩, ⟨.polynomial 67, [38, 93, 76, 95, 16, 94, 45], ⟨478, true, (21731/125000)⟩⟩, ⟨.polynomial 34, [104, 18, 100, 88, 48, 86, 71], ⟨569, true, (109587/500000)⟩⟩, ⟨.polynomial 37, [102, 13, 78, 27, 56, 85, 50], ⟨78, true, (39261/200000)⟩⟩, ⟨.polynomial 40, [11, 5, 97], ⟨25, true, (53307/125000)⟩⟩, ⟨.polynomial 41, [30, 108, 5], ⟨34, true, (537897/1000000)⟩⟩, ⟨.polynomial 68, [112, 74, 52], ⟨359, true, (353273/1000000)⟩⟩, ⟨.polynomial 42, [19, 75, 105], ⟨369, false, (97813/200000)⟩⟩]
def state13 : List Endpoint := [⟨369, false, (97813/200000)⟩, ⟨359, true, (353273/1000000)⟩, ⟨34, true, (537897/1000000)⟩, ⟨25, true, (53307/125000)⟩, ⟨78, true, (39261/200000)⟩, ⟨569, true, (109587/500000)⟩, ⟨478, true, (21731/125000)⟩, ⟨147, true, (64467/250000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 44, [110, 109, 16], ⟨15, true, (415227/1000000)⟩⟩, ⟨.polynomial 45, [111, 107, 6], ⟨59, true, (202587/500000)⟩⟩, ⟨.polynomial 46, [109, 108, 13], ⟨79, true, (302641/1000000)⟩⟩, ⟨.polynomial 69, [56, 71, 97], ⟨235, true, (360571/1000000)⟩⟩, ⟨.polynomial 47, [18, 103, 96], ⟨123, true, (207617/500000)⟩⟩, ⟨.polynomial 48, [73, 104, 21], ⟨256, false, (122759/250000)⟩⟩, ⟨.polynomial 48, [74, 31, 105], ⟨156, false, (15341/40000)⟩⟩, ⟨.polynomial 70, [108, 20, 56], ⟨256, true, (358653/1000000)⟩⟩]
def state14 : List Endpoint := [⟨256, true, (358653/1000000)⟩, ⟨156, false, (15341/40000)⟩, ⟨256, false, (122759/250000)⟩, ⟨123, true, (207617/500000)⟩, ⟨235, true, (360571/1000000)⟩, ⟨79, true, (302641/1000000)⟩, ⟨59, true, (202587/500000)⟩, ⟨15, true, (415227/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨256, true, (358653/1000000)⟩, ⟨156, false, (15341/40000)⟩, ⟨256, false, (122759/250000)⟩, ⟨123, true, (207617/500000)⟩, ⟨235, true, (360571/1000000)⟩, ⟨79, true, (302641/1000000)⟩, ⟨59, true, (202587/500000)⟩, ⟨15, true, (415227/1000000)⟩, ⟨369, false, (97813/200000)⟩, ⟨359, true, (353273/1000000)⟩, ⟨34, true, (537897/1000000)⟩, ⟨25, true, (53307/125000)⟩, ⟨78, true, (39261/200000)⟩, ⟨569, true, (109587/500000)⟩, ⟨478, true, (21731/125000)⟩, ⟨147, true, (64467/250000)⟩, ⟨347, true, (205071/1000000)⟩, ⟨57, true, (167417/1000000)⟩, ⟨46, true, (61089/500000)⟩, ⟨679, true, (116641/1000000)⟩, ⟨367, true, (29183/250000)⟩, ⟨267, true, (30803/250000)⟩, ⟨27, true, (166039/1000000)⟩, ⟨156, true, (229227/1000000)⟩, ⟨138, true, (2513/15625)⟩, ⟨389, true, (33209/250000)⟩, ⟨247, true, (147909/1000000)⟩, ⟨36, true, (238247/1000000)⟩, ⟨568, true, (412639/1000000)⟩, ⟨125, true, (742291/1000000)⟩, ⟨124, true, (8957/12500)⟩, ⟨39, true, (142029/200000)⟩, ⟨37, true, (119913/500000)⟩, ⟨457, false, (233421/1000000)⟩, ⟨468, false, (620077/1000000)⟩, ⟨356, false, (175361/250000)⟩, ⟨467, true, (11671/100000)⟩, ⟨456, true, (35381/250000)⟩, ⟨234, true, (202069/1000000)⟩, ⟨358, true, (109703/1000000)⟩, ⟨567, false, (213413/1000000)⟩, ⟨159, false, (10618921489/50000000000)⟩, ⟨458, false, (168397082069/1000000000000)⟩, ⟨389, false, (93136476369/200000000000)⟩, ⟨134, false, (861197/1000000)⟩, ⟨259, false, (67001/100000)⟩, ⟨125, false, (81326221773/100000000000)⟩, ⟨124, false, (861197/1000000)⟩, ⟨235, false, (719207/1000000)⟩, ⟨89, false, (174141/200000)⟩, ⟨59, false, (11667621141/20000000000)⟩, ⟨58, false, (174141/200000)⟩, ⟨15, false, (124789291/195312500)⟩, ⟨39, false, (82031185177/100000000000)⟩, ⟨13, false, (124789291/195312500)⟩, ⟨35, false, (2728/3125)⟩, ⟨34, false, (627546499/781250000)⟩, ⟨25, false, (3085583313/5000000000)⟩, ⟨24, false, (60711396359/100000000000)⟩, ⟨23, false, (14568976199/50000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (138803/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (784363/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (397/3125)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨245, true, (18673778227/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (153703501/781250000)⟩, ⟨38, true, (4777889853/40000000000)⟩, ⟨35, true, (784363/1000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28, 30, 38, 39, 40, 41, 42, 50, 51, 53, 55, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 109, 110, 111, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.polynomial 49, [75, 21, 62], ⟨127, true, (77303/250000)⟩⟩, ⟨.polynomial 71, [17, 21, 37], ⟨346, true, (438513/1000000)⟩⟩, ⟨.polynomial 50, [72, 71, 3], ⟨356, true, (246919/500000)⟩⟩, ⟨.polynomial 51, [23, 70, 22], ⟨369, true, (326373/1000000)⟩⟩, ⟨.polynomial 72, [40, 18, 64], ⟨468, true, (191779/500000)⟩⟩, ⟨.polynomial 52, [45, 38], ⟨456, false, (34563/125000)⟩⟩, ⟨.polynomial 73, [15, 49], ⟨589, true, (96229/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,1, false⟩, [65, 33, 92, 29, 14, 36, 73], ⟨157, true, (298591/1000000)⟩⟩]
def state15 : List Endpoint := [⟨157, true, (298591/1000000)⟩, ⟨589, true, (96229/500000)⟩, ⟨456, false, (34563/125000)⟩, ⟨468, true, (191779/500000)⟩, ⟨369, true, (326373/1000000)⟩, ⟨356, true, (246919/500000)⟩, ⟨346, true, (438513/1000000)⟩, ⟨127, true, (77303/250000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [65, 84, 25, 30, 18, 46, 80], ⟨347, true, (209311/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,6, false⟩, [65, 0, 94, 41, 93, 6, 46], ⟨567, true, (30779/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [64, 79, 93, 37, 96, 82, 76], ⟨456, true, (141571/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [64, 78, 16, 43, 97, 83, 75], ⟨457, true, (117319/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 8,9, false⟩, [65, 79, 17, 44, 91, 37], ⟨789, true, (127687/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [65, 36, 96, 97, 98, 1, 28], ⟨467, true, (120537/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 8,9, true⟩, [64, 27, 94, 98, 63, 7], ⟨689, false, (562417/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,4, true⟩, [62, 30, 14, 41, 62], ⟨247, false, (294117/1000000)⟩⟩]
def state16 : List Endpoint := [⟨247, false, (294117/1000000)⟩, ⟨689, false, (562417/1000000)⟩, ⟨467, true, (120537/1000000)⟩, ⟨789, true, (127687/1000000)⟩, ⟨457, true, (117319/1000000)⟩, ⟨456, true, (141571/1000000)⟩, ⟨567, true, (30779/200000)⟩, ⟨347, true, (209311/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [62, 39, 91, 16, 94, 55, 40], ⟨368, true, (15603/125000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 0,2, false⟩, [63, 9, 16, 93, 28, 106], ⟨27, true, (86389/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 0,5, false⟩, [64, 10, 17, 94, 75, 25], ⟨57, false, (264429/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,1, false⟩, [65, 11, 18, 95, 65], ⟨127, false, (52709/125000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,5, false⟩, [66, 12, 19, 96, 24, 90], ⟨357, true, (222079/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,8, false⟩, [67, 13, 20, 97, 99, 60, 45], ⟨378, true, (107107/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 5,1, true⟩, [68, 14, 21, 98, 68], ⟨157, false, (411051/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 3,4, false⟩, [25, 13, 44, 99, 61, 95, 21], ⟨347, true, (104773/500000)⟩⟩]
def state17 : List Endpoint := [⟨347, true, (104773/500000)⟩, ⟨157, false, (411051/1000000)⟩, ⟨378, true, (107107/1000000)⟩, ⟨357, true, (222079/1000000)⟩, ⟨127, false, (52709/125000)⟩, ⟨57, false, (264429/1000000)⟩, ⟨27, true, (86389/500000)⟩, ⟨368, true, (15603/125000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(2,5,6), 7, 1,9, true⟩, [26, 14, 45, 100, 98, 87, 85], ⟨179, true, (75647/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,1, false⟩, [5, 87, 46, 100, 55, 40], ⟨146, true, (21491/100000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,1, false⟩, [6, 88, 47, 101, 55, 18], ⟨156, true, (229567/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,7, false⟩, [7, 89, 48, 102, 103, 4], ⟨567, false, (8369/40000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 1,9, true⟩, [8, 90, 49, 103, 102, 3], ⟨169, true, (94901/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [64, 19, 49, 8, 100, 94, 24], ⟨478, true, (184991/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 5,8, true⟩, [38, 49, 97, 50, 69, 58, 23], ⟨578, true, (187061/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 4,5, true⟩, [65, 91, 1, 17, 25, 73], ⟨457, false, (214019/1000000)⟩⟩]
def state18 : List Endpoint := [⟨457, false, (214019/1000000)⟩, ⟨578, true, (187061/1000000)⟩, ⟨478, true, (184991/1000000)⟩, ⟨169, true, (94901/1000000)⟩, ⟨567, false, (8369/40000)⟩, ⟨156, true, (229567/1000000)⟩, ⟨146, true, (21491/100000)⟩, ⟨179, true, (75647/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨457, false, (214019/1000000)⟩, ⟨578, true, (187061/1000000)⟩, ⟨478, true, (184991/1000000)⟩, ⟨169, true, (94901/1000000)⟩, ⟨567, false, (8369/40000)⟩, ⟨156, true, (229567/1000000)⟩, ⟨146, true, (21491/100000)⟩, ⟨179, true, (75647/500000)⟩, ⟨347, true, (104773/500000)⟩, ⟨157, false, (411051/1000000)⟩, ⟨378, true, (107107/1000000)⟩, ⟨127, false, (52709/125000)⟩, ⟨57, false, (264429/1000000)⟩, ⟨27, true, (86389/500000)⟩, ⟨368, true, (15603/125000)⟩, ⟨247, false, (294117/1000000)⟩, ⟨689, false, (562417/1000000)⟩, ⟨467, true, (120537/1000000)⟩, ⟨789, true, (127687/1000000)⟩, ⟨456, true, (141571/1000000)⟩, ⟨567, true, (30779/200000)⟩, ⟨157, true, (298591/1000000)⟩, ⟨456, false, (34563/125000)⟩, ⟨369, true, (326373/1000000)⟩, ⟨127, true, (77303/250000)⟩, ⟨123, true, (207617/500000)⟩, ⟨235, true, (360571/1000000)⟩, ⟨59, true, (202587/500000)⟩, ⟨369, false, (97813/200000)⟩, ⟨359, true, (353273/1000000)⟩, ⟨78, true, (39261/200000)⟩, ⟨569, true, (109587/500000)⟩, ⟨57, true, (167417/1000000)⟩, ⟨46, true, (61089/500000)⟩, ⟨679, true, (116641/1000000)⟩, ⟨367, true, (29183/250000)⟩, ⟨267, true, (30803/250000)⟩, ⟨36, true, (238247/1000000)⟩, ⟨39, true, (142029/200000)⟩, ⟨468, false, (620077/1000000)⟩, ⟨356, false, (175361/250000)⟩, ⟨358, true, (109703/1000000)⟩, ⟨159, false, (10618921489/50000000000)⟩, ⟨458, false, (168397082069/1000000000000)⟩, ⟨134, false, (861197/1000000)⟩, ⟨259, false, (67001/100000)⟩, ⟨125, false, (81326221773/100000000000)⟩, ⟨124, false, (861197/1000000)⟩, ⟨235, false, (719207/1000000)⟩, ⟨89, false, (174141/200000)⟩, ⟨59, false, (11667621141/20000000000)⟩, ⟨58, false, (174141/200000)⟩, ⟨15, false, (124789291/195312500)⟩, ⟨39, false, (82031185177/100000000000)⟩, ⟨13, false, (124789291/195312500)⟩, ⟨35, false, (2728/3125)⟩, ⟨34, false, (627546499/781250000)⟩, ⟨25, false, (3085583313/5000000000)⟩, ⟨24, false, (60711396359/100000000000)⟩, ⟨23, false, (14568976199/50000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (138803/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (784363/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (397/3125)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨245, true, (18673778227/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (153703501/781250000)⟩, ⟨38, true, (4777889853/40000000000)⟩, ⟨35, true, (784363/1000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 24, 26, 28, 31, 35, 36, 38, 40, 41, 44, 45, 49, 50, 51, 52, 53, 59, 63, 66, 67, 71, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(6,8,9), 7, 0,3, false⟩, [16, 18, 34, 60, 37, 85, 38], ⟨37, true, (48819/200000)⟩⟩, ⟨.polynomial 53, [80, 36], ⟨39, true, (358291/500000)⟩⟩, ⟨.polynomial 54, [19, 63], ⟨124, true, (720387/1000000)⟩⟩, ⟨.polynomial 0, [23, 64], ⟨125, true, (150749/200000)⟩⟩, ⟨.polynomial 55, [17, 36, 78], ⟨25, true, (86639/200000)⟩⟩, ⟨.polynomial 58, [38, 86, 11], ⟨14, true, (53761/125000)⟩⟩, ⟨.polynomial 74, [38, 36, 7], ⟨58, true, (550783/1000000)⟩⟩, ⟨.polynomial 3, [53, 80, 12], ⟨256, false, (61337/125000)⟩⟩]
def state19 : List Endpoint := [⟨256, false, (61337/125000)⟩, ⟨58, true, (550783/1000000)⟩, ⟨14, true, (53761/125000)⟩, ⟨25, true, (86639/200000)⟩, ⟨125, true, (150749/200000)⟩, ⟨124, true, (720387/1000000)⟩, ⟨39, true, (358291/500000)⟩, ⟨37, true, (48819/200000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 59, [82, 44, 28], ⟨256, true, (370107/1000000)⟩⟩, ⟨.polynomial 75, [82, 81, 12], ⟨129, true, (280901/1000000)⟩⟩, ⟨.polynomial 76, [18, 45, 27], ⟨346, true, (89363/200000)⟩⟩, ⟨.polynomial 60, [78, 77, 18], ⟨139, true, (168647/500000)⟩⟩, ⟨.polynomial 61, [29, 14, 72], ⟨468, true, (6227/15625)⟩⟩, ⟨.polynomial 5, [33, 14, 73], ⟨568, true, (108489/250000)⟩⟩, ⟨.polynomial 8, [100, 92, 12, 96, 64], ⟨36, true, (239273/1000000)⟩⟩, ⟨.polynomial 9, [97, 92, 8, 93, 65], ⟨68, true, (198437/1000000)⟩⟩]
def state20 : List Endpoint := [⟨68, true, (198437/1000000)⟩, ⟨36, true, (239273/1000000)⟩, ⟨568, true, (108489/250000)⟩, ⟨468, true, (6227/15625)⟩, ⟨139, true, (168647/500000)⟩, ⟨346, true, (89363/200000)⟩, ⟨129, true, (280901/1000000)⟩, ⟨256, true, (370107/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 10, [91, 40, 13, 90, 62], ⟨247, true, (153379/1000000)⟩⟩, ⟨.polynomial 14, [102, 46, 15, 58, 72], ⟨389, true, (138389/1000000)⟩⟩, ⟨.polynomial 63, [43, 59, 94, 87, 66], ⟨138, true, (82381/500000)⟩⟩, ⟨.polynomial 77, [83, 50, 82, 5, 41], ⟨589, true, (8787/40000)⟩⟩, ⟨.polynomial 78, [16, 81, 93, 41, 31], ⟨156, true, (232093/1000000)⟩⟩, ⟨.polynomial 79, [94, 28, 11, 82, 32], ⟨169, true, (2383/25000)⟩⟩, ⟨.polynomial 80, [54, 46, 102, 96, 31], ⟨27, true, (94531/500000)⟩⟩, ⟨.polynomial 81, [97, 84, 47, 43, 32], ⟨267, true, (17101/125000)⟩⟩]
def state21 : List Endpoint := [⟨267, true, (17101/125000)⟩, ⟨27, true, (94531/500000)⟩, ⟨169, true, (2383/25000)⟩, ⟨156, true, (232093/1000000)⟩, ⟨589, true, (8787/40000)⟩, ⟨138, true, (82381/500000)⟩, ⟨389, true, (138389/1000000)⟩, ⟨247, true, (153379/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 26, [49, 106, 92, 19, 97, 110, 76], ⟨236, true, (47533/200000)⟩⟩, ⟨.polynomial 64, [85, 111, 35, 107, 39, 57, 76], ⟨367, true, (59609/500000)⟩⟩, ⟨.polynomial 65, [0, 53, 92, 108, 49, 58, 81], ⟨679, true, (127833/1000000)⟩⟩, ⟨.polynomial 82, [37, 54, 9, 59, 93, 20, 82], ⟨789, true, (134929/1000000)⟩⟩, ⟨.polynomial 29, [103, 108, 93, 5, 24, 111, 75], ⟨57, true, (34473/200000)⟩⟩, ⟨.polynomial 31, [23, 103, 109, 104, 112, 25, 86], ⟨147, true, (262829/1000000)⟩⟩, ⟨.polynomial 83, [19, 104, 47, 56, 4, 105, 22], ⟨347, true, (1749/8000)⟩⟩, ⟨.polynomial 34, [113, 19, 109, 100, 58, 99, 85], ⟨569, true, (111121/500000)⟩⟩]
def state22 : List Endpoint := [⟨569, true, (111121/500000)⟩, ⟨347, true, (1749/8000)⟩, ⟨147, true, (262829/1000000)⟩, ⟨57, true, (34473/200000)⟩, ⟨789, true, (134929/1000000)⟩, ⟨679, true, (127833/1000000)⟩, ⟨367, true, (59609/500000)⟩, ⟨236, true, (47533/200000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨569, true, (111121/500000)⟩, ⟨347, true, (1749/8000)⟩, ⟨147, true, (262829/1000000)⟩, ⟨57, true, (34473/200000)⟩, ⟨789, true, (134929/1000000)⟩, ⟨679, true, (127833/1000000)⟩, ⟨367, true, (59609/500000)⟩, ⟨236, true, (47533/200000)⟩, ⟨267, true, (17101/125000)⟩, ⟨27, true, (94531/500000)⟩, ⟨169, true, (2383/25000)⟩, ⟨156, true, (232093/1000000)⟩, ⟨589, true, (8787/40000)⟩, ⟨138, true, (82381/500000)⟩, ⟨389, true, (138389/1000000)⟩, ⟨247, true, (153379/1000000)⟩, ⟨68, true, (198437/1000000)⟩, ⟨36, true, (239273/1000000)⟩, ⟨568, true, (108489/250000)⟩, ⟨468, true, (6227/15625)⟩, ⟨256, true, (370107/1000000)⟩, ⟨125, true, (150749/200000)⟩, ⟨39, true, (358291/500000)⟩, ⟨37, true, (48819/200000)⟩, ⟨457, false, (214019/1000000)⟩, ⟨567, false, (8369/40000)⟩, ⟨57, false, (264429/1000000)⟩, ⟨247, false, (294117/1000000)⟩, ⟨467, true, (120537/1000000)⟩, ⟨456, true, (141571/1000000)⟩, ⟨567, true, (30779/200000)⟩, ⟨127, true, (77303/250000)⟩, ⟨123, true, (207617/500000)⟩, ⟨59, true, (202587/500000)⟩, ⟨369, false, (97813/200000)⟩, ⟨359, true, (353273/1000000)⟩, ⟨468, false, (620077/1000000)⟩, ⟨356, false, (175361/250000)⟩, ⟨358, true, (109703/1000000)⟩, ⟨159, false, (10618921489/50000000000)⟩, ⟨458, false, (168397082069/1000000000000)⟩, ⟨134, false, (861197/1000000)⟩, ⟨259, false, (67001/100000)⟩, ⟨125, false, (81326221773/100000000000)⟩, ⟨124, false, (861197/1000000)⟩, ⟨235, false, (719207/1000000)⟩, ⟨89, false, (174141/200000)⟩, ⟨59, false, (11667621141/20000000000)⟩, ⟨58, false, (174141/200000)⟩, ⟨15, false, (124789291/195312500)⟩, ⟨39, false, (82031185177/100000000000)⟩, ⟨13, false, (124789291/195312500)⟩, ⟨35, false, (2728/3125)⟩, ⟨34, false, (627546499/781250000)⟩, ⟨25, false, (3085583313/5000000000)⟩, ⟨24, false, (60711396359/100000000000)⟩, ⟨23, false, (14568976199/50000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (138803/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (784363/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (397/3125)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨245, true, (18673778227/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (153703501/781250000)⟩, ⟨38, true, (4777889853/40000000000)⟩, ⟨35, true, (784363/1000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 23, 28, 30, 31, 32, 36, 44, 47, 49, 51, 52, 56, 57, 59, 60, 61, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 37, [75, 14, 57, 22, 16, 63, 34], ⟨78, true, (100157/500000)⟩⟩, ⟨.polynomial 84, [31, 15, 58, 36, 19, 64, 35], ⟨578, true, (38649/200000)⟩⟩, ⟨.polynomial 40, [11, 5, 73], ⟨25, true, (454427/1000000)⟩⟩, ⟨.polynomial 41, [26, 82, 4], ⟨34, true, (13893/25000)⟩⟩, ⟨.polynomial 68, [86, 54, 37], ⟨359, true, (14769/40000)⟩⟩, ⟨.polynomial 42, [22, 55, 79], ⟨369, false, (488039/1000000)⟩⟩, ⟨.polynomial 85, [85, 32, 30], ⟨45, false, (48181/125000)⟩⟩, ⟨.polynomial 44, [85, 84, 18], ⟨15, true, (418093/1000000)⟩⟩]
def state23 : List Endpoint := [⟨15, true, (418093/1000000)⟩, ⟨45, false, (48181/125000)⟩, ⟨369, false, (488039/1000000)⟩, ⟨359, true, (14769/40000)⟩, ⟨34, true, (13893/25000)⟩, ⟨25, true, (454427/1000000)⟩, ⟨578, true, (38649/200000)⟩, ⟨78, true, (100157/500000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 45, [86, 82, 8], ⟨59, true, (204121/500000)⟩⟩, ⟨.polynomial 46, [84, 83, 14], ⟨79, true, (313833/1000000)⟩⟩, ⟨.polynomial 69, [42, 53, 76], ⟨235, true, (193167/500000)⟩⟩, ⟨.polynomial 47, [18, 81, 76], ⟨123, true, (84733/200000)⟩⟩, ⟨.polynomial 86, [39, 83, 36], ⟨245, false, (12973/31250)⟩⟩, ⟨.polynomial 87, [28, 44, 15], ⟨124, true, (36271/50000)⟩⟩, ⟨.polynomial 48, [57, 84, 25], ⟨256, false, (48817/100000)⟩⟩, ⟨.polynomial 48, [58, 35, 85], ⟨156, false, (87539/250000)⟩⟩]
def state24 : List Endpoint := [⟨156, false, (87539/250000)⟩, ⟨256, false, (48817/100000)⟩, ⟨124, true, (36271/50000)⟩, ⟨245, false, (12973/31250)⟩, ⟨123, true, (84733/200000)⟩, ⟨235, true, (193167/500000)⟩, ⟨79, true, (313833/1000000)⟩, ⟨59, true, (204121/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 70, [87, 24, 46], ⟨256, true, (383703/1000000)⟩⟩, ⟨.polynomial 49, [87, 25, 75], ⟨127, true, (40351/125000)⟩⟩, ⟨.polynomial 88, [88, 87, 28], ⟨129, true, (7033/25000)⟩⟩, ⟨.polynomial 71, [20, 25, 47], ⟨346, true, (22919/50000)⟩⟩, ⟨.polynomial 50, [86, 85, 4], ⟨356, true, (527207/1000000)⟩⟩, ⟨.polynomial 51, [27, 84, 26], ⟨369, true, (340051/1000000)⟩⟩, ⟨.polynomial 89, [52, 20, 79], ⟨568, true, (22007/50000)⟩⟩, ⟨.polynomial 52, [48, 47], ⟨456, false, (264577/1000000)⟩⟩]
def state25 : List Endpoint := [⟨456, false, (264577/1000000)⟩, ⟨568, true, (22007/50000)⟩, ⟨369, true, (340051/1000000)⟩, ⟨356, true, (527207/1000000)⟩, ⟨346, true, (22919/50000)⟩, ⟨129, true, (7033/25000)⟩, ⟨127, true, (40351/125000)⟩, ⟨256, true, (383703/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 90, [13, 11], ⟨234, true, (114779/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,1, false⟩, [80, 40, 104, 34, 17, 46, 87], ⟨157, true, (7589/25000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [80, 97, 29, 35, 22, 1, 94], ⟨347, true, (55069/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,6, false⟩, [80, 0, 106, 50, 105, 6, 56], ⟨567, true, (158031/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [79, 93, 105, 45, 108, 96, 90], ⟨456, true, (14159/100000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [79, 92, 19, 52, 109, 97, 89], ⟨457, true, (14723/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [79, 41, 107, 108, 109, 0, 32], ⟨467, true, (121327/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 8,9, true⟩, [78, 31, 105, 109, 77, 43], ⟨689, false, (279039/500000)⟩⟩]
def state26 : List Endpoint := [⟨689, false, (279039/500000)⟩, ⟨467, true, (121327/1000000)⟩, ⟨457, true, (14723/125000)⟩, ⟨456, true, (14159/100000)⟩, ⟨567, true, (158031/1000000)⟩, ⟨347, true, (55069/250000)⟩, ⟨157, true, (7589/25000)⟩, ⟨234, true, (114779/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 2,4, true⟩, [76, 34, 14, 47, 76], ⟨247, false, (6889/25000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 2,3, false⟩, [76, 44, 103, 16, 22, 21], ⟨236, true, (244067/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [77, 45, 104, 17, 107, 72, 47], ⟨368, true, (128767/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 5,1, true⟩, [78, 46, 105, 18, 78], ⟨156, false, (4207/12500)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 0,2, false⟩, [79, 10, 18, 107, 33, 119], ⟨27, true, (19101/100000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,4, false⟩, [80, 11, 19, 108, 109, 23], ⟨247, true, (39269/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,1, false⟩, [81, 12, 20, 109, 81], ⟨127, false, (416703/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,5, false⟩, [82, 13, 21, 110, 28, 105], ⟨357, true, (233899/1000000)⟩⟩]
def state27 : List Endpoint := [⟨357, true, (233899/1000000)⟩, ⟨127, false, (416703/1000000)⟩, ⟨247, true, (39269/250000)⟩, ⟨27, true, (19101/100000)⟩, ⟨156, false, (4207/12500)⟩, ⟨368, true, (128767/1000000)⟩, ⟨236, true, (244067/1000000)⟩, ⟨247, false, (6889/25000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨357, true, (233899/1000000)⟩, ⟨127, false, (416703/1000000)⟩, ⟨247, true, (39269/250000)⟩, ⟨27, true, (19101/100000)⟩, ⟨156, false, (4207/12500)⟩, ⟨368, true, (128767/1000000)⟩, ⟨236, true, (244067/1000000)⟩, ⟨247, false, (6889/25000)⟩, ⟨689, false, (279039/500000)⟩, ⟨467, true, (121327/1000000)⟩, ⟨456, true, (14159/100000)⟩, ⟨567, true, (158031/1000000)⟩, ⟨157, true, (7589/25000)⟩, ⟨234, true, (114779/500000)⟩, ⟨456, false, (264577/1000000)⟩, ⟨568, true, (22007/50000)⟩, ⟨369, true, (340051/1000000)⟩, ⟨356, true, (527207/1000000)⟩, ⟨346, true, (22919/50000)⟩, ⟨129, true, (7033/25000)⟩, ⟨127, true, (40351/125000)⟩, ⟨256, false, (48817/100000)⟩, ⟨235, true, (193167/500000)⟩, ⟨59, true, (204121/500000)⟩, ⟨45, false, (48181/125000)⟩, ⟨369, false, (488039/1000000)⟩, ⟨359, true, (14769/40000)⟩, ⟨78, true, (100157/500000)⟩, ⟨147, true, (262829/1000000)⟩, ⟨57, true, (34473/200000)⟩, ⟨789, true, (134929/1000000)⟩, ⟨679, true, (127833/1000000)⟩, ⟨367, true, (59609/500000)⟩, ⟨267, true, (17101/125000)⟩, ⟨169, true, (2383/25000)⟩, ⟨589, true, (8787/40000)⟩, ⟨138, true, (82381/500000)⟩, ⟨36, true, (239273/1000000)⟩, ⟨468, true, (6227/15625)⟩, ⟨125, true, (150749/200000)⟩, ⟨39, true, (358291/500000)⟩, ⟨468, false, (620077/1000000)⟩, ⟨356, false, (175361/250000)⟩, ⟨358, true, (109703/1000000)⟩, ⟨159, false, (10618921489/50000000000)⟩, ⟨458, false, (168397082069/1000000000000)⟩, ⟨134, false, (861197/1000000)⟩, ⟨259, false, (67001/100000)⟩, ⟨125, false, (81326221773/100000000000)⟩, ⟨124, false, (861197/1000000)⟩, ⟨235, false, (719207/1000000)⟩, ⟨89, false, (174141/200000)⟩, ⟨59, false, (11667621141/20000000000)⟩, ⟨58, false, (174141/200000)⟩, ⟨15, false, (124789291/195312500)⟩, ⟨39, false, (82031185177/100000000000)⟩, ⟨13, false, (124789291/195312500)⟩, ⟨35, false, (2728/3125)⟩, ⟨34, false, (627546499/781250000)⟩, ⟨25, false, (3085583313/5000000000)⟩, ⟨23, false, (14568976199/50000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (138803/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (784363/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (397/3125)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨245, true, (18673778227/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (153703501/781250000)⟩, ⟨38, true, (4777889853/40000000000)⟩, ⟨35, true, (784363/1000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 25, 29, 31, 33, 34, 35, 39, 42, 43, 44, 45, 46, 48, 50, 52, 53, 57, 59, 61, 62, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 3,8, false⟩, [48, 12, 20, 75, 77, 43, 36], ⟨378, true, (26959/250000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 3,4, false⟩, [22, 12, 34, 76, 14, 73, 19], ⟨347, true, (223349/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 1,9, true⟩, [23, 13, 35, 77, 21, 65, 36], ⟨179, true, (30881/200000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,4, true⟩, [4, 65, 36, 77, 52, 10], ⟨246, false, (134573/250000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,1, false⟩, [5, 66, 37, 78, 43, 16], ⟨156, true, (235969/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 1,9, true⟩, [6, 67, 38, 79, 24, 2], ⟨169, true, (19449/200000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [48, 17, 38, 6, 77, 71, 44], ⟨478, true, (194879/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 5,8, true⟩, [32, 38, 74, 39, 50, 22, 42], ⟨578, true, (99767/500000)⟩⟩]
def state28 : List Endpoint := [⟨578, true, (99767/500000)⟩, ⟨478, true, (194879/1000000)⟩, ⟨169, true, (19449/200000)⟩, ⟨156, true, (235969/1000000)⟩, ⟨246, false, (134573/250000)⟩, ⟨179, true, (30881/200000)⟩, ⟨347, true, (223349/1000000)⟩, ⟨378, true, (26959/250000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(4,6,8), 7, 4,5, true⟩, [49, 69, 1, 17, 22, 53], ⟨457, false, (206077/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,3, false⟩, [17, 39, 40, 70, 46, 94, 49], ⟨37, true, (123963/500000)⟩⟩, ⟨.polynomial 53, [89, 42], ⟨39, true, (179767/250000)⟩⟩, ⟨.polynomial 0, [22, 73], ⟨125, true, (757881/1000000)⟩⟩, ⟨.polynomial 55, [15, 41, 87], ⟨25, true, (3651/8000)⟩⟩, ⟨.polynomial 74, [42, 40, 5], ⟨58, true, (572213/1000000)⟩⟩, ⟨.polynomial 2, [20, 88, 83], ⟨123, true, (430067/1000000)⟩⟩, ⟨.polynomial 91, [17, 35, 43], ⟨124, true, (742713/1000000)⟩⟩]
def state29 : List Endpoint := [⟨124, true, (742713/1000000)⟩, ⟨123, true, (430067/1000000)⟩, ⟨58, true, (572213/1000000)⟩, ⟨25, true, (3651/8000)⟩, ⟨125, true, (757881/1000000)⟩, ⟨39, true, (179767/250000)⟩, ⟨37, true, (123963/500000)⟩, ⟨457, false, (206077/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 3, [64, 90, 11], ⟨256, false, (242147/500000)⟩⟩, ⟨.polynomial 59, [92, 50, 28], ⟨256, true, (387839/1000000)⟩⟩, ⟨.polynomial 75, [92, 91, 12], ⟨129, true, (56649/200000)⟩⟩, ⟨.polynomial 76, [17, 51, 28], ⟨346, true, (231947/500000)⟩⟩, ⟨.polynomial 60, [88, 87, 17], ⟨139, true, (68081/200000)⟩⟩, ⟨.polynomial 8, [107, 99, 10, 103, 73], ⟨36, true, (23967/100000)⟩⟩, ⟨.polynomial 10, [98, 42, 6, 97, 70], ⟨247, true, (79527/500000)⟩⟩, ⟨.polynomial 14, [108, 49, 12, 66, 80], ⟨389, true, (35221/250000)⟩⟩]
def state30 : List Endpoint := [⟨389, true, (35221/250000)⟩, ⟨247, true, (79527/500000)⟩, ⟨36, true, (23967/100000)⟩, ⟨139, true, (68081/200000)⟩, ⟨346, true, (231947/500000)⟩, ⟨129, true, (56649/200000)⟩, ⟨256, true, (387839/1000000)⟩, ⟨256, false, (242147/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨389, true, (35221/250000)⟩, ⟨247, true, (79527/500000)⟩, ⟨36, true, (23967/100000)⟩, ⟨139, true, (68081/200000)⟩, ⟨346, true, (231947/500000)⟩, ⟨129, true, (56649/200000)⟩, ⟨256, true, (387839/1000000)⟩, ⟨256, false, (242147/500000)⟩, ⟨124, true, (742713/1000000)⟩, ⟨123, true, (430067/1000000)⟩, ⟨58, true, (572213/1000000)⟩, ⟨25, true, (3651/8000)⟩, ⟨125, true, (757881/1000000)⟩, ⟨39, true, (179767/250000)⟩, ⟨37, true, (123963/500000)⟩, ⟨457, false, (206077/1000000)⟩, ⟨246, false, (134573/250000)⟩, ⟨179, true, (30881/200000)⟩, ⟨378, true, (26959/250000)⟩, ⟨127, false, (416703/1000000)⟩, ⟨156, false, (4207/12500)⟩, ⟨368, true, (128767/1000000)⟩, ⟨247, false, (6889/25000)⟩, ⟨467, true, (121327/1000000)⟩, ⟨456, true, (14159/100000)⟩, ⟨567, true, (158031/1000000)⟩, ⟨157, true, (7589/25000)⟩, ⟨369, true, (340051/1000000)⟩, ⟨356, true, (527207/1000000)⟩, ⟨127, true, (40351/125000)⟩, ⟨235, true, (193167/500000)⟩, ⟨59, true, (204121/500000)⟩, ⟨45, false, (48181/125000)⟩, ⟨147, true, (262829/1000000)⟩, ⟨57, true, (34473/200000)⟩, ⟨358, true, (109703/1000000)⟩, ⟨159, false, (10618921489/50000000000)⟩, ⟨134, false, (861197/1000000)⟩, ⟨259, false, (67001/100000)⟩, ⟨125, false, (81326221773/100000000000)⟩, ⟨124, false, (861197/1000000)⟩, ⟨235, false, (719207/1000000)⟩, ⟨89, false, (174141/200000)⟩, ⟨59, false, (11667621141/20000000000)⟩, ⟨58, false, (174141/200000)⟩, ⟨15, false, (124789291/195312500)⟩, ⟨39, false, (82031185177/100000000000)⟩, ⟨13, false, (124789291/195312500)⟩, ⟨35, false, (2728/3125)⟩, ⟨34, false, (627546499/781250000)⟩, ⟨25, false, (3085583313/5000000000)⟩, ⟨23, false, (14568976199/50000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (138803/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (784363/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (397/3125)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨245, true, (18673778227/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (153703501/781250000)⟩, ⟨38, true, (4777889853/40000000000)⟩, ⟨35, true, (784363/1000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 20, 21, 23, 25, 28, 29, 31, 33, 34, 35, 36, 40, 41, 44, 46, 47, 48, 52, 53, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 63, [9, 35, 68, 61, 41], ⟨138, true, (10439/62500)⟩⟩, ⟨.polynomial 92, [11, 56, 32, 57, 33], ⟨589, true, (236561/1000000)⟩⟩, ⟨.polynomial 93, [10, 55, 67, 35, 21], ⟨146, true, (224417/1000000)⟩⟩, ⟨.polynomial 78, [15, 56, 68, 29, 22], ⟨156, true, (59223/250000)⟩⟩, ⟨.polynomial 79, [69, 21, 9, 57, 23], ⟨169, true, (48837/500000)⟩⟩, ⟨.polynomial 94, [11, 65, 70, 33, 25], ⟨236, true, (5057/20000)⟩⟩, ⟨.polynomial 95, [12, 59, 71, 31, 26], ⟨267, true, (150837/1000000)⟩⟩, ⟨.polynomial 64, [59, 84, 25, 80, 28, 41, 51], ⟨367, true, (60393/500000)⟩⟩]
def state31 : List Endpoint := [⟨367, true, (60393/500000)⟩, ⟨267, true, (150837/1000000)⟩, ⟨236, true, (5057/20000)⟩, ⟨169, true, (48837/500000)⟩, ⟨156, true, (59223/250000)⟩, ⟨146, true, (224417/1000000)⟩, ⟨589, true, (236561/1000000)⟩, ⟨138, true, (10439/62500)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 65, [0, 39, 66, 81, 35, 42, 56], ⟨679, true, (4173/31250)⟩⟩, ⟨.polynomial 82, [27, 40, 9, 43, 67, 19, 57], ⟨789, true, (139207/1000000)⟩⟩, ⟨.polynomial 83, [14, 76, 33, 40, 2, 77, 17], ⟨347, true, (232441/1000000)⟩⟩, ⟨.polynomial 96, [8, 77, 64, 78, 34, 23, 18], ⟨147, true, (268821/1000000)⟩⟩, ⟨.polynomial 34, [85, 15, 81, 73, 43, 72, 59], ⟨569, true, (223141/1000000)⟩⟩, ⟨.polynomial 97, [64, 24, 61], ⟨235, false, (141593/200000)⟩⟩, ⟨.polynomial 45, [87, 83, 1], ⟨59, true, (409141/1000000)⟩⟩, ⟨.polynomial 46, [85, 84, 6], ⟨79, true, (19971/62500)⟩⟩]
def state32 : List Endpoint := [⟨79, true, (19971/62500)⟩, ⟨59, true, (409141/1000000)⟩, ⟨235, false, (141593/200000)⟩, ⟨569, true, (223141/1000000)⟩, ⟨147, true, (268821/1000000)⟩, ⟨347, true, (232441/1000000)⟩, ⟨789, true, (139207/1000000)⟩, ⟨679, true, (4173/31250)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 69, [25, 55, 77], ⟨235, true, (401167/1000000)⟩⟩, ⟨.polynomial 47, [11, 82, 77], ⟨123, true, (8777/20000)⟩⟩, ⟨.polynomial 86, [40, 84, 33], ⟨245, false, (388637/1000000)⟩⟩, ⟨.polynomial 87, [20, 48, 7], ⟨124, true, (750683/1000000)⟩⟩, ⟨.polynomial 48, [59, 85, 16], ⟨256, false, (483371/1000000)⟩⟩, ⟨.polynomial 48, [60, 27, 86], ⟨156, false, (41553/125000)⟩⟩, ⟨.polynomial 70, [88, 15, 47], ⟨256, true, (100467/250000)⟩⟩, ⟨.polynomial 49, [88, 16, 76], ⟨127, true, (336837/1000000)⟩⟩]
def state33 : List Endpoint := [⟨127, true, (336837/1000000)⟩, ⟨256, true, (100467/250000)⟩, ⟨156, false, (41553/125000)⟩, ⟨256, false, (483371/1000000)⟩, ⟨124, true, (750683/1000000)⟩, ⟨245, false, (388637/1000000)⟩, ⟨123, true, (8777/20000)⟩, ⟨235, true, (401167/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨127, true, (336837/1000000)⟩, ⟨256, true, (100467/250000)⟩, ⟨156, false, (41553/125000)⟩, ⟨256, false, (483371/1000000)⟩, ⟨124, true, (750683/1000000)⟩, ⟨245, false, (388637/1000000)⟩, ⟨123, true, (8777/20000)⟩, ⟨235, true, (401167/1000000)⟩, ⟨79, true, (19971/62500)⟩, ⟨59, true, (409141/1000000)⟩, ⟨235, false, (141593/200000)⟩, ⟨569, true, (223141/1000000)⟩, ⟨147, true, (268821/1000000)⟩, ⟨347, true, (232441/1000000)⟩, ⟨789, true, (139207/1000000)⟩, ⟨679, true, (4173/31250)⟩, ⟨367, true, (60393/500000)⟩, ⟨267, true, (150837/1000000)⟩, ⟨169, true, (48837/500000)⟩, ⟨156, true, (59223/250000)⟩, ⟨589, true, (236561/1000000)⟩, ⟨138, true, (10439/62500)⟩, ⟨247, true, (79527/500000)⟩, ⟨36, true, (23967/100000)⟩, ⟨125, true, (757881/1000000)⟩, ⟨39, true, (179767/250000)⟩, ⟨37, true, (123963/500000)⟩, ⟨246, false, (134573/250000)⟩, ⟨467, true, (121327/1000000)⟩, ⟨456, true, (14159/100000)⟩, ⟨358, true, (109703/1000000)⟩, ⟨159, false, (10618921489/50000000000)⟩, ⟨134, false, (861197/1000000)⟩, ⟨259, false, (67001/100000)⟩, ⟨125, false, (81326221773/100000000000)⟩, ⟨124, false, (861197/1000000)⟩, ⟨89, false, (174141/200000)⟩, ⟨59, false, (11667621141/20000000000)⟩, ⟨58, false, (174141/200000)⟩, ⟨15, false, (124789291/195312500)⟩, ⟨39, false, (82031185177/100000000000)⟩, ⟨13, false, (124789291/195312500)⟩, ⟨35, false, (2728/3125)⟩, ⟨34, false, (627546499/781250000)⟩, ⟨25, false, (3085583313/5000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (138803/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (784363/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (397/3125)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨245, true, (18673778227/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (153703501/781250000)⟩, ⟨38, true, (4777889853/40000000000)⟩, ⟨35, true, (784363/1000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 22, 23, 25, 26, 36, 37, 38, 40, 47, 48, 59, 60, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 88, [57, 56, 18], ⟨129, true, (141837/500000)⟩⟩, ⟨.polynomial 71, [14, 17, 29], ⟨346, true, (237277/500000)⟩⟩, ⟨.polynomial 50, [55, 54, 4], ⟨356, true, (544939/1000000)⟩⟩, ⟨.polynomial 51, [19, 53, 18], ⟨369, true, (173661/500000)⟩⟩, ⟨.polynomial 90, [11, 9], ⟨234, true, (248763/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,6, false⟩, [48, 18, 71, 31, 70, 2, 34], ⟨567, true, (80161/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [47, 58, 70, 29, 73, 61, 55], ⟨456, true, (141597/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [47, 57, 15, 33, 74, 62, 55], ⟨457, true, (5901/50000)⟩⟩]
def state34 : List Endpoint := [⟨457, true, (5901/50000)⟩, ⟨456, true, (141597/1000000)⟩, ⟨567, true, (80161/500000)⟩, ⟨234, true, (248763/1000000)⟩, ⟨369, true, (173661/500000)⟩, ⟨356, true, (544939/1000000)⟩, ⟨346, true, (237277/500000)⟩, ⟨129, true, (141837/500000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [47, 27, 72, 73, 74, 0, 20], ⟨467, true, (122233/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 8,9, true⟩, [46, 20, 70, 74, 45, 29], ⟨689, false, (277693/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,4, true⟩, [45, 22, 10, 32, 45], ⟨247, false, (255539/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 5,1, false⟩, [38, 2, 28, 33, 35, 60, 30], ⟨157, true, (308363/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 2,3, false⟩, [46, 31, 69, 13, 19, 18], ⟨236, true, (262729/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [47, 32, 70, 14, 73, 43, 34], ⟨368, true, (4109/31250)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 5,1, true⟩, [48, 33, 71, 15, 48], ⟨156, false, (63679/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,4, false⟩, [49, 3, 15, 73, 74, 19], ⟨247, true, (81593/500000)⟩⟩]
def state35 : List Endpoint := [⟨247, true, (81593/500000)⟩, ⟨156, false, (63679/200000)⟩, ⟨368, true, (4109/31250)⟩, ⟨236, true, (262729/1000000)⟩, ⟨157, true, (308363/1000000)⟩, ⟨247, false, (255539/1000000)⟩, ⟨689, false, (277693/500000)⟩, ⟨467, true, (122233/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 2,1, false⟩, [50, 4, 16, 74, 50], ⟨127, false, (4119/10000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,8, false⟩, [51, 5, 17, 75, 77, 47, 38], ⟨378, true, (108383/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,1, true⟩, [52, 6, 18, 76, 53, 67], ⟨147, false, (43567/125000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 5,1, true⟩, [53, 7, 19, 77, 53], ⟨157, false, (191713/500000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 3,4, false⟩, [23, 14, 37, 78, 15, 75, 18], ⟨347, true, (234273/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 1,9, true⟩, [24, 15, 38, 79, 20, 68, 39], ⟨179, true, (157141/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,4, true⟩, [5, 68, 39, 79, 57, 11], ⟨246, false, (530007/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,1, false⟩, [6, 69, 40, 80, 47, 11], ⟨156, true, (240739/1000000)⟩⟩]
def state36 : List Endpoint := [⟨156, true, (240739/1000000)⟩, ⟨246, false, (530007/1000000)⟩, ⟨179, true, (157141/1000000)⟩, ⟨347, true, (234273/1000000)⟩, ⟨157, false, (191713/500000)⟩, ⟨147, false, (43567/125000)⟩, ⟨378, true, (108383/1000000)⟩, ⟨127, false, (4119/10000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(6,8,9), 7, 0,3, false⟩, [14, 38, 39, 69, 47, 92, 49], ⟨37, true, (62497/250000)⟩⟩, ⟨.polynomial 0, [19, 71], ⟨125, true, (190043/250000)⟩⟩, ⟨.polynomial 2, [13, 83, 78], ⟨123, true, (448729/1000000)⟩⟩, ⟨.polynomial 91, [11, 27, 39], ⟨124, true, (192211/250000)⟩⟩, ⟨.polynomial 3, [62, 85, 4], ⟨256, false, (119881/250000)⟩⟩, ⟨.polynomial 59, [87, 46, 23], ⟨256, true, (404159/1000000)⟩⟩, ⟨.polynomial 76, [9, 46, 21], ⟨346, true, (119323/250000)⟩⟩, ⟨.polynomial 60, [82, 81, 9], ⟨139, true, (343141/1000000)⟩⟩]
def state37 : List Endpoint := [⟨139, true, (343141/1000000)⟩, ⟨346, true, (119323/250000)⟩, ⟨256, true, (404159/1000000)⟩, ⟨256, false, (119881/250000)⟩, ⟨124, true, (192211/250000)⟩, ⟨123, true, (448729/1000000)⟩, ⟨125, true, (190043/250000)⟩, ⟨37, true, (62497/250000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨139, true, (343141/1000000)⟩, ⟨346, true, (119323/250000)⟩, ⟨256, true, (404159/1000000)⟩, ⟨256, false, (119881/250000)⟩, ⟨124, true, (192211/250000)⟩, ⟨123, true, (448729/1000000)⟩, ⟨125, true, (190043/250000)⟩, ⟨37, true, (62497/250000)⟩, ⟨246, false, (530007/1000000)⟩, ⟨157, false, (191713/500000)⟩, ⟨147, false, (43567/125000)⟩, ⟨378, true, (108383/1000000)⟩, ⟨127, false, (4119/10000)⟩, ⟨156, false, (63679/200000)⟩, ⟨368, true, (4109/31250)⟩, ⟨157, true, (308363/1000000)⟩, ⟨467, true, (122233/1000000)⟩, ⟨457, true, (5901/50000)⟩, ⟨456, true, (141597/1000000)⟩, ⟨567, true, (80161/500000)⟩, ⟨369, true, (173661/500000)⟩, ⟨127, true, (336837/1000000)⟩, ⟨235, true, (401167/1000000)⟩, ⟨59, true, (409141/1000000)⟩, ⟨235, false, (141593/200000)⟩, ⟨147, true, (268821/1000000)⟩, ⟨358, true, (109703/1000000)⟩, ⟨159, false, (10618921489/50000000000)⟩, ⟨134, false, (861197/1000000)⟩, ⟨259, false, (67001/100000)⟩, ⟨125, false, (81326221773/100000000000)⟩, ⟨124, false, (861197/1000000)⟩, ⟨59, false, (11667621141/20000000000)⟩, ⟨58, false, (174141/200000)⟩, ⟨15, false, (124789291/195312500)⟩, ⟨39, false, (82031185177/100000000000)⟩, ⟨13, false, (124789291/195312500)⟩, ⟨35, false, (2728/3125)⟩, ⟨34, false, (627546499/781250000)⟩, ⟨25, false, (3085583313/5000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (138803/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (784363/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (397/3125)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨245, true, (18673778227/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (153703501/781250000)⟩, ⟨35, true, (784363/1000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 6, 7, 9, 12, 13, 14, 15, 17, 18, 20, 23, 24, 25, 26, 28, 32, 39, 41, 42, 44, 62, 63, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.polynomial 10, [52, 21, 4, 51, 30], ⟨247, true, (165263/1000000)⟩⟩, ⟨.polynomial 63, [6, 27, 54, 47, 25], ⟨138, true, (21571/125000)⟩⟩, ⟨.polynomial 98, [50, 0, 49, 48, 30], ⟨358, true, (110159/1000000)⟩⟩, ⟨.polynomial 17, [9, 48, 53, 49, 16], ⟨123, true, (451143/1000000)⟩⟩, ⟨.polynomial 93, [8, 45, 54, 29, 16], ⟨146, true, (234287/1000000)⟩⟩, ⟨.polynomial 78, [11, 46, 55, 20, 17], ⟨156, true, (30157/125000)⟩⟩, ⟨.polynomial 95, [8, 47, 56, 25, 19], ⟨267, true, (164879/1000000)⟩⟩, ⟨.polynomial 21, [66, 28, 63, 6, 17], ⟨27, true, (222169/1000000)⟩⟩]
def state38 : List Endpoint := [⟨27, true, (222169/1000000)⟩, ⟨267, true, (164879/1000000)⟩, ⟨156, true, (30157/125000)⟩, ⟨146, true, (234287/1000000)⟩, ⟨123, true, (451143/1000000)⟩, ⟨358, true, (110159/1000000)⟩, ⟨138, true, (21571/125000)⟩, ⟨247, true, (165263/1000000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 99, [67, 23, 64, 25, 18], ⟨57, true, (88377/500000)⟩⟩, ⟨.polynomial 100, [60, 34, 30, 26, 18], ⟨247, true, (84441/500000)⟩⟩, ⟨.polynomial 64, [50, 71, 21, 68, 24, 1, 43], ⟨367, true, (61023/500000)⟩⟩, ⟨.polynomial 65, [0, 34, 55, 69, 31, 2, 48], ⟨679, true, (137433/1000000)⟩⟩, ⟨.polynomial 29, [64, 68, 55, 4, 18, 71, 43], ⟨57, true, (35679/200000)⟩⟩, ⟨.polynomial 83, [14, 64, 29, 35, 2, 65, 16], ⟨347, true, (121177/500000)⟩⟩, ⟨.polynomial 96, [9, 65, 55, 66, 30, 20, 17], ⟨147, true, (137713/500000)⟩⟩, ⟨.polynomial 34, [73, 15, 69, 61, 38, 60, 51], ⟨569, true, (22367/100000)⟩⟩]
def state39 : List Endpoint := [⟨569, true, (22367/100000)⟩, ⟨147, true, (137713/500000)⟩, ⟨347, true, (121177/500000)⟩, ⟨57, true, (35679/200000)⟩, ⟨679, true, (137433/1000000)⟩, ⟨367, true, (61023/500000)⟩, ⟨247, true, (84441/500000)⟩, ⟨57, true, (88377/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 40, [8, 3, 67], ⟨25, true, (123391/250000)⟩⟩, ⟨.polynomial 44, [75, 74, 11], ⟨15, true, (53407/125000)⟩⟩, ⟨.polynomial 45, [76, 72, 2], ⟨59, true, (40967/100000)⟩⟩, ⟨.polynomial 46, [74, 73, 7], ⟨79, true, (323433/1000000)⟩⟩, ⟨.polynomial 69, [16, 50, 66], ⟨235, true, (422243/1000000)⟩⟩, ⟨.polynomial 87, [11, 42, 6], ⟨124, true, (156229/200000)⟩⟩, ⟨.polynomial 48, [52, 24, 72], ⟨156, false, (39513/125000)⟩⟩, ⟨.polynomial 70, [74, 16, 42], ⟨256, true, (418201/1000000)⟩⟩]
def state40 : List Endpoint := [⟨256, true, (418201/1000000)⟩, ⟨156, false, (39513/125000)⟩, ⟨124, true, (156229/200000)⟩, ⟨235, true, (422243/1000000)⟩, ⟨79, true, (323433/1000000)⟩, ⟨59, true, (40967/100000)⟩, ⟨15, true, (53407/125000)⟩, ⟨25, true, (123391/250000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨256, true, (418201/1000000)⟩, ⟨156, false, (39513/125000)⟩, ⟨124, true, (156229/200000)⟩, ⟨235, true, (422243/1000000)⟩, ⟨79, true, (323433/1000000)⟩, ⟨59, true, (40967/100000)⟩, ⟨15, true, (53407/125000)⟩, ⟨25, true, (123391/250000)⟩, ⟨147, true, (137713/500000)⟩, ⟨347, true, (121177/500000)⟩, ⟨57, true, (35679/200000)⟩, ⟨679, true, (137433/1000000)⟩, ⟨367, true, (61023/500000)⟩, ⟨247, true, (84441/500000)⟩, ⟨267, true, (164879/1000000)⟩, ⟨156, true, (30157/125000)⟩, ⟨358, true, (110159/1000000)⟩, ⟨138, true, (21571/125000)⟩, ⟨125, true, (190043/250000)⟩, ⟨37, true, (62497/250000)⟩, ⟨246, false, (530007/1000000)⟩, ⟨456, true, (141597/1000000)⟩, ⟨159, false, (10618921489/50000000000)⟩, ⟨259, false, (67001/100000)⟩, ⟨125, false, (81326221773/100000000000)⟩, ⟨124, false, (861197/1000000)⟩, ⟨59, false, (11667621141/20000000000)⟩, ⟨58, false, (174141/200000)⟩, ⟨15, false, (124789291/195312500)⟩, ⟨39, false, (82031185177/100000000000)⟩, ⟨35, false, (2728/3125)⟩, ⟨34, false, (627546499/781250000)⟩, ⟨25, false, (3085583313/5000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (138803/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (784363/1000000)⟩, ⟨345, true, (397/3125)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨245, true, (18673778227/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (153703501/781250000)⟩, ⟨35, true, (784363/1000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 17, 18, 21, 22, 30, 31, 32, 42, 51, 53, 54, 55, 56, 57, 58, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.polynomial 49, [42, 14, 34], ⟨127, true, (350879/1000000)⟩⟩, ⟨.polynomial 50, [40, 39, 2], ⟨356, true, (561259/1000000)⟩⟩, ⟨.polynomial 51, [14, 39, 13], ⟨369, true, (352479/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,6, false⟩, [34, 12, 54, 22, 53, 1, 24], ⟨567, true, (81169/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [33, 41, 8, 23, 56, 44, 39], ⟨457, true, (59091/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [33, 20, 54, 55, 56, 0, 13], ⟨467, true, (61609/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,4, true⟩, [31, 14, 5, 19, 31], ⟨247, false, (58723/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,5, true⟩, [32, 15, 6, 20, 51, 31], ⟨257, false, (29147/200000)⟩⟩]
def state41 : List Endpoint := [⟨257, false, (29147/200000)⟩, ⟨247, false, (58723/250000)⟩, ⟨467, true, (61609/500000)⟩, ⟨457, true, (59091/500000)⟩, ⟨567, true, (81169/500000)⟩, ⟨369, true, (352479/1000000)⟩, ⟨356, true, (561259/1000000)⟩, ⟨127, true, (350879/1000000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(2,4,6), 7, 5,1, false⟩, [28, 2, 22, 21, 26, 44, 23], ⟨157, true, (157953/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [33, 24, 51, 9, 54, 25, 26], ⟨368, true, (67939/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 5,1, true⟩, [34, 25, 52, 10, 34], ⟨156, false, (151031/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 5,9, true⟩, [35, 26, 53, 11, 34, 33], ⟨569, false, (179033/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 0,2, false⟩, [36, 3, 11, 55, 19, 66], ⟨27, true, (223581/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 0,5, false⟩, [37, 4, 12, 56, 45, 19], ⟨57, false, (57859/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,4, false⟩, [38, 5, 13, 57, 58, 16], ⟨247, true, (84947/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,1, false⟩, [39, 6, 14, 58, 39], ⟨127, false, (404357/1000000)⟩⟩]
def state42 : List Endpoint := [⟨127, false, (404357/1000000)⟩, ⟨247, true, (84947/500000)⟩, ⟨57, false, (57859/250000)⟩, ⟨27, true, (223581/1000000)⟩, ⟨569, false, (179033/500000)⟩, ⟨156, false, (151031/500000)⟩, ⟨368, true, (67939/500000)⟩, ⟨157, true, (157953/500000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 3,8, false⟩, [40, 7, 15, 59, 61, 32, 33], ⟨378, true, (54751/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,1, true⟩, [41, 8, 16, 60, 42, 53], ⟨147, false, (33127/100000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 5,1, true⟩, [42, 9, 17, 61, 42], ⟨157, false, (46173/125000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,4, true⟩, [3, 53, 33, 61, 44, 12], ⟨246, false, (12977/25000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,5, true⟩, [4, 54, 34, 62, 44, 12], ⟨256, false, (472689/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,1, false⟩, [5, 55, 35, 63, 39, 12], ⟨156, true, (61873/250000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,7, false⟩, [6, 56, 36, 64, 65, 3], ⟨567, false, (89041/500000)⟩⟩, ⟨.polynomial 53, [70, 35], ⟨39, true, (90237/125000)⟩⟩]
def state43 : List Endpoint := [⟨39, true, (90237/125000)⟩, ⟨567, false, (89041/500000)⟩, ⟨156, true, (61873/250000)⟩, ⟨256, false, (472689/1000000)⟩, ⟨246, false, (12977/25000)⟩, ⟨157, false, (46173/125000)⟩, ⟨147, false, (33127/100000)⟩, ⟨378, true, (54751/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨39, true, (90237/125000)⟩, ⟨567, false, (89041/500000)⟩, ⟨156, true, (61873/250000)⟩, ⟨256, false, (472689/1000000)⟩, ⟨246, false, (12977/25000)⟩, ⟨157, false, (46173/125000)⟩, ⟨147, false, (33127/100000)⟩, ⟨378, true, (54751/500000)⟩, ⟨247, true, (84947/500000)⟩, ⟨57, false, (57859/250000)⟩, ⟨27, true, (223581/1000000)⟩, ⟨569, false, (179033/500000)⟩, ⟨156, false, (151031/500000)⟩, ⟨368, true, (67939/500000)⟩, ⟨157, true, (157953/500000)⟩, ⟨467, true, (61609/500000)⟩, ⟨457, true, (59091/500000)⟩, ⟨567, true, (81169/500000)⟩, ⟨369, true, (352479/1000000)⟩, ⟨127, true, (350879/1000000)⟩, ⟨235, true, (422243/1000000)⟩, ⟨59, true, (40967/100000)⟩, ⟨57, true, (35679/200000)⟩, ⟨267, true, (164879/1000000)⟩, ⟨124, false, (861197/1000000)⟩, ⟨59, false, (11667621141/20000000000)⟩, ⟨58, false, (174141/200000)⟩, ⟨39, false, (82031185177/100000000000)⟩, ⟨35, false, (2728/3125)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (138803/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨345, true, (397/3125)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨245, true, (18673778227/100000000000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (784363/1000000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 21, 23, 27, 29, 34, 38, 49, 50, 51, 53, 54, 57, 58, 59, 60, 61, 64, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 77] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 0, [17, 30], ⟨125, true, (190547/250000)⟩⟩, ⟨.polynomial 55, [11, 23, 38], ⟨25, true, (7734/15625)⟩⟩, ⟨.polynomial 101, [45, 44, 4], ⟨15, true, (108373/250000)⟩⟩, ⟨.polynomial 102, [11, 26, 18], ⟨246, true, (457991/1000000)⟩⟩, ⟨.polynomial 59, [41, 27, 21], ⟨256, true, (420217/1000000)⟩⟩, ⟨.polynomial 59, [8, 42, 22], ⟨267, false, (217351/1000000)⟩⟩, ⟨.polynomial 8, [51, 45, 6, 49, 31], ⟨36, true, (240121/1000000)⟩⟩, ⟨.polynomial 103, [4, 23, 29, 39, 12], ⟨45, true, (6429/31250)⟩⟩]
def state44 : List Endpoint := [⟨45, true, (6429/31250)⟩, ⟨36, true, (240121/1000000)⟩, ⟨267, false, (217351/1000000)⟩, ⟨256, true, (420217/1000000)⟩, ⟨246, true, (457991/1000000)⟩, ⟨15, true, (108373/250000)⟩, ⟨25, true, (7734/15625)⟩, ⟨125, true, (190547/250000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 104, [51, 43, 47, 3, 19], ⟨26, true, (133297/1000000)⟩⟩, ⟨.polynomial 105, [0, 39, 49, 45, 3], ⟨16, true, (96827/1000000)⟩⟩, ⟨.polynomial 106, [6, 40, 46, 25, 4], ⟨146, true, (248687/1000000)⟩⟩, ⟨.polynomial 95, [6, 41, 47, 28, 23], ⟨267, true, (179359/1000000)⟩⟩, ⟨.polynomial 95, [7, 42, 48, 29, 6], ⟨156, true, (249263/1000000)⟩⟩, ⟨.polynomial 99, [57, 27, 54, 29, 19], ⟨57, true, (188221/1000000)⟩⟩, ⟨.polynomial 99, [23, 20, 58, 28, 30], ⟨17, false, (200067/500000)⟩⟩, ⟨.polynomial 107, [52, 30, 3, 31, 16], ⟨247, true, (183377/1000000)⟩⟩]
def state45 : List Endpoint := [⟨247, true, (183377/1000000)⟩, ⟨17, false, (200067/500000)⟩, ⟨57, true, (188221/1000000)⟩, ⟨156, true, (249263/1000000)⟩, ⟨267, true, (179359/1000000)⟩, ⟨146, true, (248687/1000000)⟩, ⟨16, true, (96827/1000000)⟩, ⟨26, true, (133297/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 108, [0, 46, 35, 31, 22], ⟨267, true, (22749/125000)⟩⟩, ⟨.polynomial 64, [46, 62, 24, 60, 30, 3, 43], ⟨367, true, (62423/500000)⟩⟩, ⟨.polynomial 65, [0, 39, 51, 61, 36, 4, 46], ⟨679, true, (28899/200000)⟩⟩, ⟨.polynomial 109, [12, 56, 1, 17, 59, 39, 22], ⟨37, true, (5221/20000)⟩⟩, ⟨.polynomial 96, [9, 57, 50, 58, 35, 19, 23], ⟨147, true, (284351/1000000)⟩⟩, ⟨.polynomial 110, [7, 6, 26], ⟨15, false, (581297/1000000)⟩⟩, ⟨.polynomial 111, [65, 8, 23], ⟨67, true, (103139/1000000)⟩⟩, ⟨.polynomial 46, [0, 62, 4], ⟨79, true, (170317/500000)⟩⟩]
def state46 : List Endpoint := [⟨79, true, (170317/500000)⟩, ⟨67, true, (103139/1000000)⟩, ⟨15, false, (581297/1000000)⟩, ⟨147, true, (284351/1000000)⟩, ⟨37, true, (5221/20000)⟩, ⟨679, true, (28899/200000)⟩, ⟨367, true, (62423/500000)⟩, ⟨267, true, (22749/125000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨79, true, (170317/500000)⟩, ⟨15, false, (581297/1000000)⟩, ⟨147, true, (284351/1000000)⟩, ⟨37, true, (5221/20000)⟩, ⟨267, true, (22749/125000)⟩, ⟨247, true, (183377/1000000)⟩, ⟨156, true, (249263/1000000)⟩, ⟨146, true, (248687/1000000)⟩, ⟨16, true, (96827/1000000)⟩, ⟨45, true, (6429/31250)⟩, ⟨246, false, (12977/25000)⟩, ⟨467, true, (61609/500000)⟩, ⟨124, false, (861197/1000000)⟩, ⟨39, false, (82031185177/100000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨345, true, (397/3125)⟩, ⟨126, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 2, 3, 4, 7, 8, 11, 13, 14, 16, 28, 39, 48, 51, 54, 55, 57, 58, 60, 67, 68] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.polynomial 112, [5, 4, 11], ⟨246, true, (488587/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [14, 17, 1, 4, 10, 18, 16], ⟨457, true, (23983/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [3, 8, 10, 21, 22, 0, 4], ⟨467, true, (4003/31250)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 4,1, true⟩, [15, 10, 21, 2, 15], ⟨146, false, (27961/100000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 1,6, true⟩, [14, 1, 8, 9, 22, 0], ⟨167, false, (88881/1000000)⟩⟩]
def state47 : List Endpoint := [⟨167, false, (88881/1000000)⟩, ⟨146, false, (27961/100000)⟩, ⟨467, true, (4003/31250)⟩, ⟨457, true, (23983/200000)⟩, ⟨246, true, (488587/1000000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9))) : False := by
  have hs := signs_hold p hc hbox hAFP hAEQ hAPS hBEQ hBFQ hBHP hBPS hCQS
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
  have hkept31 := retain_endpoints hstate30 retainChecked31
  have hstate31 := replayWithCorners_sound hs hx hr hkept31 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hkept34 := retain_endpoints hstate33 retainChecked34
  have hstate34 := replayWithCorners_sound hs hx hr hkept34 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hkept38 := retain_endpoints hstate37 retainChecked38
  have hstate38 := replayWithCorners_sound hs hx hr hkept38 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hkept41 := retain_endpoints hstate40 retainChecked41
  have hstate41 := replayWithCorners_sound hs hx hr hkept41 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hkept44 := retain_endpoints hstate43 retainChecked44
  have hstate44 := replayWithCorners_sound hs hx hr hkept44 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hkept47 := retain_endpoints hstate46 retainChecked47
  have hstate47 := replayWithCorners_sound hs hx hr hkept47 checked47
  exact false_of_endpoints (index := areaIndex (1,6,7))
    (l := 19) (u := 0) (low := (93/1000)) (high := (88881/1000000))
    hstate47 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage1

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9))) : False := by
  have hbox := BoundsRpmppp.bounds_hold p hc  hAFP hAEQ hAPS hBEQ hBFQ
  have hbox := Stage0.phaseOne_box p hc hbox hAFP hAEQ hAPS hBEQ hBFQ hBHP hBPS hCQS
  exact Stage1.excluded p hc hbox hAFP hAEQ hAPS hBEQ hBFQ hBHP hBPS hCQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rpmpppmmm
