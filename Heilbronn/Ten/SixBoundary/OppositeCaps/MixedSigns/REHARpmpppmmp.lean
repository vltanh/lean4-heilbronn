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

/-! The scalar contradiction of the HA/RE route Rpmpppmmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rpmpppmmp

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

def facts : List SFact := [Bracket.fact (5,7,0) false, Bracket.fact (6,4,0) false, Bracket.fact (6,8,1) true, Bracket.fact (6,8,9) true, Bracket.fact (7,2,9) false, Bracket.fact (3,7,5) false, Bracket.fact (3,6,9) false, Bracket.fact (7,9,4) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,5) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) true, Bracket.fact (0,4,7) false, Bracket.fact (0,6,9) true, Bracket.fact (2,4,7) true, Bracket.fact (2,5,7) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,7,9) true] ++ base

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
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) true :: Bracket.fact (0,4,7) false :: Bracket.fact (0,6,9) true :: Bracket.fact (2,4,7) true :: Bracket.fact (2,5,7) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) true hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) false hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,9) true hAPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) true hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb17 := (Bracket.fact (6,8,1) true) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (7,2,9) false) :: (Bracket.fact (3,7,5) false) :: (Bracket.fact (3,6,9) false) :: (Bracket.fact (7,9,4) false) :: (Bracket.fact (2,7,8) false) :: (Bracket.fact (2,6,5) false) :: tb9
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central false, .hull 3, false, false⟩, ⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨4, .central true, .hull 2, .hull 4, false, false⟩, ⟨6, .hull 4, .central false, .hull 3, false, false⟩, ⟨5, .hull 5, .central true, .hull 4, false, false⟩, ⟨6, .central true, .hull 3, .hull 4, false, false⟩, ⟨6, .hull 5, .central false, .hull 3, false, true⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩]) ht9 (by rfl)
  let tb19 := (Bracket.fact (5,7,0) false) :: (Bracket.fact (6,4,0) false) :: tb17
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨0, .central false, .hull 4, .hull 5, false, false⟩, ⟨0, .hull 5, .central true, .hull 4, false, false⟩]) ht17 (by rfl)
  exact ht19

def seeds : List Endpoint := [⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨129, false, (232978764609/440000000000)⟩, ⟨128, false, (26152696417/31500500000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨29, false, (141943953/251000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (279/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨134, true, (22562911/50200000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨79, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (5490071387/31500500000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((52059629949/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (232978764609/440000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((232978764609/440000000000))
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
    cap_seed hs (2,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((189/251))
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
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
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
    cap_seed hs (0,5,9) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((41580/63001))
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
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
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
    cap_seed hs (0,2,9) true (141943953/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((141943953/251000000))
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
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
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
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,4,5,1,7⟩
def clause : Clause := [[(-1,[245, 127]), (-1,[124, 257]), (1,[247, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(1,[123, 146]), (-1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨1,2,3,5,6⟩
def clause : Clause := [[(1,[123, 156]), (-1,[125, 136]), (-1,[126, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨1,2,3,5,9⟩
def clause : Clause := [[(-1,[123, 159]), (1,[125, 139]), (-1,[129, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨7,0,2,4,1⟩
def clause : Clause := [[(1,[27, 147]), (-1,[47, 127]), (-1,[17, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.six 0 4 2 5 1 7
def clause : Clause := [[(-1,[125, 47]), (1,[157, 24]), (-1,[127, 45]), (-1,[257, 14])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 0 5 2 3 1 6
def clause : Clause := [[(-1,[123, 56]), (-1,[136, 25]), (-1,[126, 35]), (1,[236, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 0 6 2 4 5 1
def clause : Clause := [[(-1,[245, 16]), (-1,[145, 26]), (1,[125, 46]), (-1,[124, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 0 7 2 4 5 1
def clause : Clause := [[(-1,[245, 17]), (-1,[145, 27]), (-1,[125, 47]), (1,[124, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 0 9 2 4 5 1
def clause : Clause := [[(-1,[245, 19]), (-1,[145, 29]), (1,[125, 49]), (-1,[124, 59])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 2 5 0 4 1 7
def clause : Clause := [[(-1,[14, 257]), (1,[147, 25]), (-1,[17, 245]), (-1,[47, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 2 5 0 4 7 9
def clause : Clause := [[(-1,[47, 259]), (1,[479, 25]), (-1,[79, 245]), (-1,[49, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 2 1 0 3 5 6
def clause : Clause := [[(-1,[35, 126]), (-1,[356, 12]), (-1,[56, 123]), (1,[36, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 3 1 0 5 6 9
def clause : Clause := [[(-1,[56, 139]), (1,[569, 13]), (-1,[69, 135]), (-1,[59, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 3 7 2 5 1 9
def clause : Clause := [[(-1,[125, 379]), (-1,[159, 237]), (-1,[129, 357]), (1,[259, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 5 7 2 3 4 1
def clause : Clause := [[(-1,[234, 157]), (-1,[134, 257]), (1,[124, 357]), (-1,[123, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 5 9 0 2 4 7
def clause : Clause := [[(1,[24, 579]), (-1,[247, 59]), (-1,[47, 259]), (-1,[27, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 6 7 2 4 5 1
def clause : Clause := [[(-1,[245, 167]), (-1,[145, 267]), (-1,[125, 467]), (1,[124, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 7 9 2 3 4 1
def clause : Clause := [[(-1,[234, 179]), (1,[134, 279]), (-1,[124, 379]), (-1,[123, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (0,2,4,7)
def clause : Clause := [[(1,[24]), (-1,[47]), (-1,[27]), (-1,[247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (0,5,1,6)
def clause : Clause := [[(1,[15]), (-1,[16]), (-1,[56]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (0,5,6,9)
def clause : Clause := [[(-1,[56]), (-1,[69]), (1,[59]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (2,5,6,7)
def clause : Clause := [[(1,[256]), (-1,[267]), (-1,[257]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [[(-1,[567]), (-1,[578]), (1,[568]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.supportPent (4,8,3,2,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C33

namespace C34
def rel : Relation := Relation.supportPent (2,3,8,7,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C34

namespace C35
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,1)]), (-1,[(4,6,7)]), (-1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C35

namespace C36
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,5,1)]), (-1,[(5,6,7)]), (-1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C36

namespace C37
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (0,4,1) 6
def clause : Clause := [[(1,[14]), (-1,[46]), (-1,[146]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (0,5,9) 6
def clause : Clause := [[(1,[59]), (-1,[56]), (-1,[569]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (3,5,6) 7
def clause : Clause := [[(1,[356]), (-1,[357]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (4,6,8) 7
def clause : Clause := [[(1,[468]), (-1,[467]), (-1,[678]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.plucker ⟨0,2,5,6,9⟩
def clause : Clause := [[(-1,[25, 69]), (1,[26, 59]), (-1,[29, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.plucker ⟨2,3,4,5,1⟩
def clause : Clause := [[(-1,[234, 125]), (1,[235, 124]), (-1,[123, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.plucker ⟨1,2,4,6,7⟩
def clause : Clause := [[(-1,[124, 167]), (-1,[126, 147]), (1,[127, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.plucker ⟨1,2,5,6,7⟩
def clause : Clause := [[(-1,[125, 167]), (-1,[126, 157]), (1,[127, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨7,0,2,5,1⟩
def clause : Clause := [[(1,[27, 157]), (-1,[57, 127]), (-1,[17, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.six 2 5 3 1 7 9
def clause : Clause := [[(1,[137, 259]), (-1,[179, 235]), (-1,[379, 125]), (-1,[139, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.six 2 1 0 4 5 6
def clause : Clause := [[(-1,[45, 126]), (-1,[456, 12]), (-1,[56, 124]), (1,[46, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.six 7 9 2 3 5 1
def clause : Clause := [[(-1,[235, 179]), (1,[135, 279]), (-1,[125, 379]), (-1,[123, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (0,2,6,9)
def clause : Clause := [[(-1,[26]), (-1,[69]), (1,[29]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C57

namespace C58
def rel : Relation := Relation.fan (0,2,9) 6
def clause : Clause := [[(1,[29]), (-1,[26]), (-1,[269]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨7,2,5,1,6⟩
def clause : Clause := [[(-1,[257, 167]), (-1,[127, 567]), (1,[267, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 2 4 0 3 1 7
def clause : Clause := [[(-1,[13, 247]), (-1,[137, 24]), (-1,[17, 234]), (1,[37, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(1,[246]), (-1,[267]), (-1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (0,2,4) 7
def clause : Clause := [[(1,[24]), (-1,[27]), (-1,[247]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (2,4,6) 7
def clause : Clause := [[(1,[246]), (-1,[247]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (3,4,6) 7
def clause : Clause := [[(1,[346]), (-1,[347]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨6,2,3,4,1⟩
def clause : Clause := [[(1,[236, 146]), (-1,[246, 136]), (-1,[126, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 2 5 4 1 6 7
def clause : Clause := [[(-1,[146, 257]), (-1,[167, 245]), (-1,[467, 125]), (1,[147, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨1,2,6,7,9⟩
def clause : Clause := [[(-1,[126, 179]), (1,[127, 169]), (-1,[129, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 4 6 2 5 1 7
def clause : Clause := [[(-1,[125, 467]), (1,[157, 246]), (-1,[127, 456]), (-1,[257, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.affine (2,1,6,9)
def clause : Clause := [[(-1,[126]), (-1,[269]), (1,[129]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨7,2,4,1,6⟩
def clause : Clause := [[(-1,[247, 167]), (-1,[127, 467]), (1,[267, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (2,5,6) 7
def clause : Clause := [[(1,[256]), (-1,[257]), (-1,[567]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨6,2,4,1,7⟩
def clause : Clause := [[(-1,[246, 167]), (-1,[126, 467]), (1,[267, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨6,2,5,1,7⟩
def clause : Clause := [[(-1,[256, 167]), (-1,[126, 567]), (1,[267, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨7,2,4,5,6⟩
def clause : Clause := [[(1,[247, 567]), (-1,[257, 467]), (-1,[267, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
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
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,3,2,6) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,7,6) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C35.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 2) (W 4) (W 1) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 4) := Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C35.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C36.terms (by
      have hS := p.triangle_spread (i := 1) (j := 5) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 5) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 5) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 5)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 2) (W 5) (W 1) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 5) := Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C36.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 5) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    signed_clause hs C57.terms (by simpa [C57.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [8, 45, 39], ⟨147, false, (100899/200000)⟩⟩, ⟨.polynomial 1, [51, 45, 49, 47, 6], ⟨234, true, (1703/15625)⟩⟩, ⟨.polynomial 2, [49, 41, 48, 44, 9], ⟨247, true, (26061/200000)⟩⟩, ⟨.polynomial 3, [49, 33, 43, 37, 12], ⟨146, true, (80563/500000)⟩⟩, ⟨.polynomial 4, [47, 34, 44, 37, 13], ⟨156, true, (172429/1000000)⟩⟩, ⟨.polynomial 5, [55, 27, 43, 38, 12], ⟨139, true, (10349/50000)⟩⟩, ⟨.polynomial 6, [67, 45, 62, 3, 5], ⟨27, true, (123493/1000000)⟩⟩, ⟨.polynomial 7, [50, 68, 46, 70, 49, 69, 23], ⟨157, true, (40323/200000)⟩⟩]
def state0 : List Endpoint := [⟨157, true, (40323/200000)⟩, ⟨27, true, (123493/1000000)⟩, ⟨139, true, (10349/50000)⟩, ⟨156, true, (172429/1000000)⟩, ⟨146, true, (80563/500000)⟩, ⟨247, true, (26061/200000)⟩, ⟨234, true, (1703/15625)⟩, ⟨147, false, (100899/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [58, 67, 38, 76, 48, 72, 19], ⟨236, true, (30653/200000)⟩⟩, ⟨.polynomial 9, [56, 66, 37, 75, 55, 68, 16], ⟨46, true, (3387/31250)⟩⟩, ⟨.polynomial 10, [57, 66, 38, 3, 53, 71, 18], ⟨57, true, (142181/1000000)⟩⟩, ⟨.polynomial 11, [58, 66, 39, 76, 57, 69, 18], ⟨49, true, (72387/250000)⟩⟩, ⟨.polynomial 12, [74, 54, 68, 59, 73, 55, 27], ⟨147, true, (19611/100000)⟩⟩, ⟨.polynomial 13, [74, 54, 64, 60, 1, 55, 28], ⟨479, true, (141597/1000000)⟩⟩, ⟨.polynomial 14, [78, 54, 46, 81, 73, 64, 21], ⟨36, true, (30129/250000)⟩⟩, ⟨.polynomial 15, [74, 9, 68, 48, 73, 45, 28], ⟨569, true, (35779/250000)⟩⟩]
def state1 : List Endpoint := [⟨569, true, (35779/250000)⟩, ⟨36, true, (30129/250000)⟩, ⟨479, true, (141597/1000000)⟩, ⟨147, true, (19611/100000)⟩, ⟨49, true, (72387/250000)⟩, ⟨57, true, (142181/1000000)⟩, ⟨46, true, (3387/31250)⟩, ⟨236, true, (30653/200000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [59, 45, 38, 65, 54, 47, 22], ⟨137, true, (131659/1000000)⟩⟩, ⟨.polynomial 17, [15, 9, 51, 59, 67, 44, 25], ⟨357, true, (102363/1000000)⟩⟩, ⟨.polynomial 18, [15, 76, 79, 59, 11, 43, 34], ⟨579, true, (106937/1000000)⟩⟩, ⟨.polynomial 19, [66, 39, 47, 56, 62, 43, 27], ⟨567, true, (25947/250000)⟩⟩, ⟨.polynomial 20, [18, 38, 66, 49, 70, 6, 23], ⟨279, true, (130273/1000000)⟩⟩, ⟨.polynomial 21, [14, 82, 18], ⟨24, true, (173399/500000)⟩⟩, ⟨.polynomial 22, [81, 79, 17], ⟨15, true, (358429/1000000)⟩⟩, ⟨.polynomial 23, [82, 76, 7], ⟨59, true, (82279/250000)⟩⟩]
def state2 : List Endpoint := [⟨59, true, (82279/250000)⟩, ⟨15, true, (358429/1000000)⟩, ⟨24, true, (173399/500000)⟩, ⟨279, true, (130273/1000000)⟩, ⟨567, true, (25947/250000)⟩, ⟨579, true, (106937/1000000)⟩, ⟨357, true, (102363/1000000)⟩, ⟨137, true, (131659/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [15, 64, 54], ⟨123, true, (67853/200000)⟩⟩, ⟨.polynomial 25, [33, 65, 21], ⟨246, false, (622369/1000000)⟩⟩, ⟨.polynomial 26, [33, 66, 21], ⟨256, false, (573901/1000000)⟩⟩, ⟨.polynomial 27, [34, 69, 19], ⟨127, false, (108943/200000)⟩⟩, ⟨.polynomial 28, [70, 65, 8], ⟨256, true, (72447/250000)⟩⟩, ⟨.polynomial 29, [71, 8, 10], ⟨259, true, (33021/100000)⟩⟩, ⟨.polynomial 30, [70, 2, 50], ⟨267, false, (71743/200000)⟩⟩, ⟨.polynomial 31, [13, 60, 12], ⟨359, true, (3023/10000)⟩⟩]
def state3 : List Endpoint := [⟨359, true, (3023/10000)⟩, ⟨267, false, (71743/200000)⟩, ⟨259, true, (33021/100000)⟩, ⟨256, true, (72447/250000)⟩, ⟨127, false, (108943/200000)⟩, ⟨256, false, (573901/1000000)⟩, ⟨246, false, (622369/1000000)⟩, ⟨123, true, (67853/200000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [12, 53, 49], ⟨568, true, (72447/250000)⟩⟩, ⟨.polynomial 33, [56, 7], ⟨248, true, (109263/1000000)⟩⟩, ⟨.polynomial 34, [25, 3], ⟨237, true, (49761/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,1, false⟩, [51, 32, 96, 28, 12, 78, 63], ⟨157, true, (244763/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [52, 33, 97, 29, 12, 6, 61], ⟨579, true, (169561/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [52, 79, 26, 30, 97, 3, 63], ⟨478, true, (6071/50000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [51, 68, 95, 23, 101, 73, 66], ⟨456, true, (130661/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 5,6, false⟩, [51, 1, 91, 100, 98, 0, 6], ⟨567, true, (30489/250000)⟩⟩]
def state4 : List Endpoint := [⟨567, true, (30489/250000)⟩, ⟨456, true, (130661/1000000)⟩, ⟨478, true, (6071/50000)⟩, ⟨579, true, (169561/1000000)⟩, ⟨157, true, (244763/1000000)⟩, ⟨237, true, (49761/500000)⟩, ⟨248, true, (109263/1000000)⟩, ⟨568, true, (72447/250000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨567, true, (30489/250000)⟩, ⟨456, true, (130661/1000000)⟩, ⟨579, true, (169561/1000000)⟩, ⟨157, true, (244763/1000000)⟩, ⟨237, true, (49761/500000)⟩, ⟨248, true, (109263/1000000)⟩, ⟨359, true, (3023/10000)⟩, ⟨259, true, (33021/100000)⟩, ⟨256, true, (72447/250000)⟩, ⟨256, false, (573901/1000000)⟩, ⟨123, true, (67853/200000)⟩, ⟨24, true, (173399/500000)⟩, ⟨357, true, (102363/1000000)⟩, ⟨137, true, (131659/1000000)⟩, ⟨479, true, (141597/1000000)⟩, ⟨147, true, (19611/100000)⟩, ⟨57, true, (142181/1000000)⟩, ⟨46, true, (3387/31250)⟩, ⟨236, true, (30653/200000)⟩, ⟨156, true, (172429/1000000)⟩, ⟨234, true, (1703/15625)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨129, false, (232978764609/440000000000)⟩, ⟨128, false, (26152696417/31500500000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨29, false, (141943953/251000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨134, true, (22562911/50200000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (5490071387/31500500000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 3, 4, 5, 6, 8, 10, 11, 13, 15, 18, 22, 23, 26, 27, 29, 30, 31, 35, 38, 40, 41, 42, 44, 45, 46, 47, 48, 49, 50, 51, 53, 54, 55, 56, 57, 59, 60, 62, 63, 65, 66, 67, 68, 69, 70, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 86, 87, 88, 93, 94, 97, 99, 101, 103, 104, 105, 107, 109] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [31, 19, 62, 63, 64, 43, 15], ⟨467, true, (107529/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [30, 47, 55, 19, 8, 7, 40], ⟨569, true, (77959/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,1, false⟩, [29, 5, 55, 57, 29], ⟨127, false, (501567/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [30, 6, 56, 58, 23, 52, 51], ⟨347, true, (151541/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 4,8, true⟩, [13, 4, 55, 59, 9, 46, 44], ⟨478, true, (126597/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 1,9, true⟩, [14, 5, 56, 60, 57, 44, 42], ⟨179, true, (5301/40000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,1, false⟩, [3, 44, 57, 60, 63, 21], ⟨146, true, (165043/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,1, false⟩, [4, 45, 58, 61, 63, 10], ⟨156, true, (10879/62500)⟩⟩]
def state5 : List Endpoint := [⟨156, true, (10879/62500)⟩, ⟨146, true, (165043/1000000)⟩, ⟨179, true, (5301/40000)⟩, ⟨478, true, (126597/1000000)⟩, ⟨347, true, (151541/1000000)⟩, ⟨127, false, (501567/1000000)⟩, ⟨569, true, (77959/500000)⟩, ⟨467, true, (107529/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 3,7, false⟩, [32, 45, 58, 62, 12, 21, 53], ⟨367, true, (20187/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,2, false⟩, [32, 23, 54, 5, 78, 20, 76], ⟨27, true, (77837/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,1, true⟩, [31, 12, 55, 22, 20, 66, 62], ⟨127, true, (171913/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,6, true⟩, [32, 13, 56, 23, 29, 19, 61], ⟨267, true, (1047/8000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [33, 14, 57, 24, 58, 4, 49], ⟨167, true, (25753/250000)⟩⟩, ⟨.polynomial 35, [12, 0], ⟨124, true, (717391/1000000)⟩⟩, ⟨.polynomial 36, [14, 1], ⟨125, true, (365909/500000)⟩⟩, ⟨.polynomial 37, [5, 31, 70], ⟨25, true, (78171/200000)⟩⟩]
def state6 : List Endpoint := [⟨25, true, (78171/200000)⟩, ⟨125, true, (365909/500000)⟩, ⟨124, true, (717391/1000000)⟩, ⟨167, true, (25753/250000)⟩, ⟨267, true, (1047/8000)⟩, ⟨127, true, (171913/500000)⟩, ⟨27, true, (77837/500000)⟩, ⟨367, true, (20187/200000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 38, [33, 78, 9], ⟨14, true, (366427/1000000)⟩⟩, ⟨.polynomial 39, [80, 77, 15], ⟨59, true, (170959/500000)⟩⟩, ⟨.polynomial 40, [80, 79, 5], ⟨17, true, (72253/250000)⟩⟩, ⟨.polynomial 41, [46, 74, 8], ⟨157, false, (50313/125000)⟩⟩, ⟨.polynomial 42, [17, 74, 7], ⟨267, false, (61111/200000)⟩⟩, ⟨.polynomial 43, [17, 34, 36], ⟨134, true, (47931/100000)⟩⟩, ⟨.polynomial 44, [34, 13, 22], ⟨356, true, (162627/500000)⟩⟩, ⟨.polynomial 45, [22, 18, 59], ⟨468, true, (163563/500000)⟩⟩]
def state7 : List Endpoint := [⟨468, true, (163563/500000)⟩, ⟨356, true, (162627/500000)⟩, ⟨134, true, (47931/100000)⟩, ⟨267, false, (61111/200000)⟩, ⟨157, false, (50313/125000)⟩, ⟨17, true, (72253/250000)⟩, ⟨59, true, (170959/500000)⟩, ⟨14, true, (366427/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 46, [8, 84, 91, 87, 54], ⟨26, true, (9439/100000)⟩⟩, ⟨.polynomial 47, [45, 10, 35, 83, 53], ⟨235, true, (19149/125000)⟩⟩, ⟨.polynomial 1, [36, 31, 85, 12, 51], ⟨234, true, (125009/1000000)⟩⟩, ⟨.polynomial 2, [85, 16, 13, 82, 54], ⟨247, true, (72653/500000)⟩⟩, ⟨.polynomial 5, [38, 67, 80, 75, 55], ⟨139, true, (106829/500000)⟩⟩, ⟨.polynomial 48, [15, 16, 83, 44, 26], ⟨146, true, (1837/10000)⟩⟩, ⟨.polynomial 49, [15, 17, 84, 33, 27], ⟨156, true, (48921/250000)⟩⟩, ⟨.polynomial 50, [47, 20, 12, 86, 11], ⟨27, true, (18823/100000)⟩⟩]
def state8 : List Endpoint := [⟨27, true, (18823/100000)⟩, ⟨156, true, (48921/250000)⟩, ⟨146, true, (1837/10000)⟩, ⟨139, true, (106829/500000)⟩, ⟨247, true, (72653/500000)⟩, ⟨234, true, (125009/1000000)⟩, ⟨235, true, (19149/125000)⟩, ⟨26, true, (9439/100000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨27, true, (18823/100000)⟩, ⟨156, true, (48921/250000)⟩, ⟨146, true, (1837/10000)⟩, ⟨139, true, (106829/500000)⟩, ⟨247, true, (72653/500000)⟩, ⟨234, true, (125009/1000000)⟩, ⟨235, true, (19149/125000)⟩, ⟨26, true, (9439/100000)⟩, ⟨468, true, (163563/500000)⟩, ⟨356, true, (162627/500000)⟩, ⟨134, true, (47931/100000)⟩, ⟨267, false, (61111/200000)⟩, ⟨17, true, (72253/250000)⟩, ⟨59, true, (170959/500000)⟩, ⟨14, true, (366427/1000000)⟩, ⟨25, true, (78171/200000)⟩, ⟨125, true, (365909/500000)⟩, ⟨124, true, (717391/1000000)⟩, ⟨167, true, (25753/250000)⟩, ⟨267, true, (1047/8000)⟩, ⟨127, true, (171913/500000)⟩, ⟨179, true, (5301/40000)⟩, ⟨347, true, (151541/1000000)⟩, ⟨467, true, (107529/1000000)⟩, ⟨456, true, (130661/1000000)⟩, ⟨579, true, (169561/1000000)⟩, ⟨157, true, (244763/1000000)⟩, ⟨123, true, (67853/200000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨128, false, (26152696417/31500500000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨29, false, (141943953/251000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (5490071387/31500500000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 26, 28, 31, 33, 34, 35, 42, 53, 54, 57, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 71, 73, 74, 75, 76, 77, 78, 81, 82, 84, 86, 87, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 8, [27, 59, 48, 15, 52, 62, 35], ⟨236, true, (88759/500000)⟩⟩, ⟨.polynomial 10, [55, 13, 47, 1, 17, 61, 34], ⟨57, true, (157151/1000000)⟩⟩, ⟨.polynomial 12, [16, 55, 14, 56, 62, 18, 40], ⟨147, true, (107661/500000)⟩⟩, ⟨.polynomial 51, [24, 9, 50, 19, 6, 56, 34], ⟨137, true, (28747/200000)⟩⟩, ⟨.polynomial 14, [66, 56, 13, 67, 63, 31, 36], ⟨36, true, (132319/1000000)⟩⟩, ⟨.polynomial 52, [66, 57, 29, 68, 64, 22, 37], ⟨46, true, (113277/1000000)⟩⟩, ⟨.polynomial 17, [11, 32, 16, 59, 33, 51, 39], ⟨357, true, (121763/1000000)⟩⟩, ⟨.polynomial 19, [61, 25, 53, 26, 23, 30, 40], ⟨567, true, (1986/15625)⟩⟩]
def state9 : List Endpoint := [⟨567, true, (1986/15625)⟩, ⟨357, true, (121763/1000000)⟩, ⟨46, true, (113277/1000000)⟩, ⟨36, true, (132319/1000000)⟩, ⟨137, true, (28747/200000)⟩, ⟨147, true, (107661/500000)⟩, ⟨57, true, (157151/1000000)⟩, ⟨236, true, (88759/500000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 53, [14, 29, 24, 55, 35, 33, 37], ⟨279, true, (166443/1000000)⟩⟩, ⟨.polynomial 54, [9, 7, 62], ⟨25, true, (438381/1000000)⟩⟩, ⟨.polynomial 55, [17, 66, 60], ⟨29, true, (28039/100000)⟩⟩, ⟨.polynomial 22, [70, 69, 12], ⟨15, true, (95421/250000)⟩⟩, ⟨.polynomial 24, [11, 64, 60], ⟨123, true, (181759/500000)⟩⟩, ⟨.polynomial 25, [46, 65, 15], ⟨246, false, (119959/200000)⟩⟩, ⟨.polynomial 26, [46, 66, 15], ⟨256, false, (275323/500000)⟩⟩, ⟨.polynomial 28, [68, 34, 7], ⟨256, true, (350979/1000000)⟩⟩]
def state10 : List Endpoint := [⟨256, true, (350979/1000000)⟩, ⟨256, false, (275323/500000)⟩, ⟨246, false, (119959/200000)⟩, ⟨123, true, (181759/500000)⟩, ⟨15, true, (95421/250000)⟩, ⟨29, true, (28039/100000)⟩, ⟨25, true, (438381/1000000)⟩, ⟨279, true, (166443/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 29, [69, 7, 41], ⟨259, true, (107251/250000)⟩⟩, ⟨.polynomial 56, [39, 13, 14], ⟨134, true, (255299/500000)⟩⟩, ⟨.polynomial 31, [11, 65, 43], ⟨359, true, (96081/250000)⟩⟩, ⟨.polynomial 33, [27, 5], ⟨248, true, (4229/31250)⟩⟩, ⟨.polynomial 34, [19, 31], ⟨237, true, (24899/200000)⟩⟩, ⟨.polynomial 57, [9], ⟨13, true, (95421/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,1, false⟩, [61, 26, 82, 22, 10, 38, 68], ⟨157, true, (51973/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,6, false⟩, [62, 27, 83, 23, 82, 7, 47], ⟨567, true, (34511/250000)⟩⟩]
def state11 : List Endpoint := [⟨567, true, (34511/250000)⟩, ⟨157, true, (51973/200000)⟩, ⟨13, true, (95421/250000)⟩, ⟨237, true, (24899/200000)⟩, ⟨248, true, (4229/31250)⟩, ⟨359, true, (96081/250000)⟩, ⟨134, true, (255299/500000)⟩, ⟨259, true, (107251/250000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [63, 28, 84, 24, 37, 7, 67], ⟨579, true, (95353/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [61, 73, 83, 20, 38, 6, 67], ⟨569, true, (84563/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [61, 27, 84, 85, 86, 71, 23], ⟨467, true, (27559/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,2, false⟩, [61, 1, 83, 86, 17, 16], ⟨26, true, (50641/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 0,2, false⟩, [60, 5, 48, 81, 18, 91], ⟨27, true, (47471/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,1, false⟩, [61, 6, 49, 82, 61], ⟨127, false, (97293/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [62, 7, 50, 83, 35, 79, 12], ⟨347, true, (83431/500000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 4,8, true⟩, [16, 7, 50, 84, 11, 75, 39], ⟨478, true, (143153/1000000)⟩⟩]
def state12 : List Endpoint := [⟨478, true, (143153/1000000)⟩, ⟨347, true, (83431/500000)⟩, ⟨127, false, (97293/200000)⟩, ⟨27, true, (47471/250000)⟩, ⟨26, true, (50641/500000)⟩, ⟨467, true, (27559/250000)⟩, ⟨569, true, (84563/500000)⟩, ⟨579, true, (95353/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨478, true, (143153/1000000)⟩, ⟨347, true, (83431/500000)⟩, ⟨127, false, (97293/200000)⟩, ⟨27, true, (47471/250000)⟩, ⟨26, true, (50641/500000)⟩, ⟨467, true, (27559/250000)⟩, ⟨579, true, (95353/500000)⟩, ⟨567, true, (34511/250000)⟩, ⟨157, true, (51973/200000)⟩, ⟨13, true, (95421/250000)⟩, ⟨237, true, (24899/200000)⟩, ⟨248, true, (4229/31250)⟩, ⟨259, true, (107251/250000)⟩, ⟨256, false, (275323/500000)⟩, ⟨123, true, (181759/500000)⟩, ⟨357, true, (121763/1000000)⟩, ⟨46, true, (113277/1000000)⟩, ⟨137, true, (28747/200000)⟩, ⟨147, true, (107661/500000)⟩, ⟨57, true, (157151/1000000)⟩, ⟨234, true, (125009/1000000)⟩, ⟨125, true, (365909/500000)⟩, ⟨124, true, (717391/1000000)⟩, ⟨167, true, (25753/250000)⟩, ⟨267, true, (1047/8000)⟩, ⟨456, true, (130661/1000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨128, false, (26152696417/31500500000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨29, false, (141943953/251000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (5490071387/31500500000)⟩, ⟨35, true, (529671/1000000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 15, 17, 19, 25, 26, 28, 29, 30, 37, 48, 49, 50, 51, 56, 60, 61, 62, 63, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(2,5,6), 7, 1,9, true⟩, [13, 7, 24, 50, 48, 39, 38], ⟨179, true, (139629/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,1, false⟩, [3, 24, 25, 50, 23, 19], ⟨146, true, (48269/250000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,1, false⟩, [4, 25, 26, 51, 23, 10], ⟨156, true, (102323/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,9, false⟩, [5, 26, 27, 52, 15, 42, 9], ⟨569, true, (182829/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,1, true⟩, [30, 10, 48, 19, 18, 25, 52], ⟨127, true, (89083/250000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [31, 11, 49, 20, 50, 2, 43], ⟨167, true, (106789/1000000)⟩⟩, ⟨.polynomial 35, [11, 0], ⟨124, true, (5791/8000)⟩⟩, ⟨.polynomial 36, [14, 1], ⟨125, true, (751683/1000000)⟩⟩]
def state13 : List Endpoint := [⟨125, true, (751683/1000000)⟩, ⟨124, true, (5791/8000)⟩, ⟨167, true, (106789/1000000)⟩, ⟨127, true, (89083/250000)⟩, ⟨569, true, (182829/1000000)⟩, ⟨156, true, (102323/500000)⟩, ⟨146, true, (48269/250000)⟩, ⟨179, true, (139629/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 37, [11, 27, 58], ⟨25, true, (88007/200000)⟩⟩, ⟨.polynomial 58, [13, 62, 56], ⟨29, true, (143641/500000)⟩⟩, ⟨.polynomial 38, [26, 65, 8], ⟨14, true, (399353/1000000)⟩⟩, ⟨.polynomial 39, [67, 64, 7], ⟨59, true, (368829/1000000)⟩⟩, ⟨.polynomial 40, [67, 66, 6], ⟨17, true, (292789/1000000)⟩⟩, ⟨.polynomial 41, [43, 63, 8], ⟨157, false, (194999/500000)⟩⟩, ⟨.polynomial 42, [16, 63, 8], ⟨267, false, (71669/250000)⟩⟩, ⟨.polynomial 43, [16, 32, 33], ⟨134, true, (525919/1000000)⟩⟩]
def state14 : List Endpoint := [⟨134, true, (525919/1000000)⟩, ⟨267, false, (71669/250000)⟩, ⟨157, false, (194999/500000)⟩, ⟨17, true, (292789/1000000)⟩, ⟨59, true, (368829/1000000)⟩, ⟨14, true, (399353/1000000)⟩, ⟨29, true, (143641/500000)⟩, ⟨25, true, (88007/200000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 45, [21, 16, 53], ⟨468, true, (346389/1000000)⟩⟩, ⟨.polynomial 46, [8, 70, 7, 73, 49], ⟨26, true, (102487/1000000)⟩⟩, ⟨.polynomial 47, [38, 10, 32, 69, 49], ⟨235, true, (43461/250000)⟩⟩, ⟨.polynomial 1, [33, 30, 71, 12, 47], ⟨234, true, (140339/1000000)⟩⟩, ⟨.polynomial 2, [71, 15, 13, 70, 50], ⟨247, true, (74209/500000)⟩⟩, ⟨.polynomial 48, [14, 15, 70, 39, 23], ⟨146, true, (200069/1000000)⟩⟩, ⟨.polynomial 49, [14, 16, 71, 30, 24], ⟨156, true, (214689/1000000)⟩⟩, ⟨.polynomial 50, [42, 18, 10, 73, 9], ⟨27, true, (53351/250000)⟩⟩]
def state15 : List Endpoint := [⟨27, true, (53351/250000)⟩, ⟨156, true, (214689/1000000)⟩, ⟨146, true, (200069/1000000)⟩, ⟨247, true, (74209/500000)⟩, ⟨234, true, (140339/1000000)⟩, ⟨235, true, (43461/250000)⟩, ⟨26, true, (102487/1000000)⟩, ⟨468, true, (346389/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 59, [74, 18, 19, 31, 10], ⟨267, true, (18949/125000)⟩⟩, ⟨.polynomial 7, [17, 82, 20, 83, 75, 14, 11], ⟨24, true, (433719/1000000)⟩⟩, ⟨.polynomial 8, [40, 82, 71, 17, 75, 85, 59], ⟨236, true, (93933/500000)⟩⟩, ⟨.polynomial 10, [78, 14, 70, 3, 19, 84, 58], ⟨57, true, (81749/500000)⟩⟩, ⟨.polynomial 60, [37, 7, 45, 2, 15, 8, 59], ⟨37, true, (36527/200000)⟩⟩, ⟨.polynomial 12, [18, 79, 16, 80, 86, 21, 64], ⟨147, true, (223317/1000000)⟩⟩, ⟨.polynomial 16, [22, 74, 69, 40, 78, 45, 59], ⟨137, true, (153331/1000000)⟩⟩, ⟨.polynomial 17, [11, 39, 15, 81, 45, 73, 62], ⟨357, true, (135981/1000000)⟩⟩]
def state16 : List Endpoint := [⟨357, true, (135981/1000000)⟩, ⟨137, true, (153331/1000000)⟩, ⟨147, true, (223317/1000000)⟩, ⟨37, true, (36527/200000)⟩, ⟨57, true, (81749/500000)⟩, ⟨236, true, (93933/500000)⟩, ⟨24, true, (433719/1000000)⟩, ⟨267, true, (18949/125000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨357, true, (135981/1000000)⟩, ⟨137, true, (153331/1000000)⟩, ⟨147, true, (223317/1000000)⟩, ⟨37, true, (36527/200000)⟩, ⟨57, true, (81749/500000)⟩, ⟨236, true, (93933/500000)⟩, ⟨267, true, (18949/125000)⟩, ⟨27, true, (53351/250000)⟩, ⟨156, true, (214689/1000000)⟩, ⟨146, true, (200069/1000000)⟩, ⟨247, true, (74209/500000)⟩, ⟨234, true, (140339/1000000)⟩, ⟨235, true, (43461/250000)⟩, ⟨26, true, (102487/1000000)⟩, ⟨468, true, (346389/1000000)⟩, ⟨267, false, (71669/250000)⟩, ⟨59, true, (368829/1000000)⟩, ⟨125, true, (751683/1000000)⟩, ⟨167, true, (106789/1000000)⟩, ⟨127, true, (89083/250000)⟩, ⟨569, true, (182829/1000000)⟩, ⟨179, true, (139629/1000000)⟩, ⟨347, true, (83431/500000)⟩, ⟨467, true, (27559/250000)⟩, ⟨579, true, (95353/500000)⟩, ⟨567, true, (34511/250000)⟩, ⟨123, true, (181759/500000)⟩, ⟨456, true, (130661/1000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨128, false, (26152696417/31500500000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨29, false, (141943953/251000000)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 20, 24, 26, 27, 28, 31, 33, 37, 38, 39, 46, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 53, [12, 21, 17, 45, 26, 24, 29], ⟨279, true, (11659/62500)⟩⟩, ⟨.polynomial 54, [8, 5, 52], ⟨25, true, (234951/500000)⟩⟩, ⟨.polynomial 55, [15, 56, 50], ⟨29, true, (288487/1000000)⟩⟩, ⟨.polynomial 22, [60, 59, 11], ⟨15, true, (400689/1000000)⟩⟩, ⟨.polynomial 24, [9, 54, 50], ⟨123, true, (186933/500000)⟩⟩, ⟨.polynomial 25, [38, 55, 14], ⟨246, false, (291713/500000)⟩⟩, ⟨.polynomial 61, [16, 25, 8], ⟨124, true, (728067/1000000)⟩⟩, ⟨.polynomial 61, [40, 26, 9], ⟨247, false, (148423/500000)⟩⟩]
def state17 : List Endpoint := [⟨247, false, (148423/500000)⟩, ⟨124, true, (728067/1000000)⟩, ⟨246, false, (291713/500000)⟩, ⟨123, true, (186933/500000)⟩, ⟨15, true, (400689/1000000)⟩, ⟨29, true, (288487/1000000)⟩, ⟨25, true, (234951/500000)⟩, ⟨279, true, (11659/62500)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 62, [18, 14, 31], ⟨246, true, (205123/500000)⟩⟩, ⟨.polynomial 26, [41, 59, 17], ⟨256, false, (531641/1000000)⟩⟩, ⟨.polynomial 28, [61, 16, 35], ⟨256, true, (95659/250000)⟩⟩, ⟨.polynomial 29, [62, 10, 35], ⟨259, true, (1881/4000)⟩⟩, ⟨.polynomial 56, [34, 13, 14], ⟨134, true, (54351/100000)⟩⟩, ⟨.polynomial 33, [27, 7], ⟨248, true, (3721/25000)⟩⟩, ⟨.polynomial 34, [19, 29], ⟨237, true, (6761/50000)⟩⟩, ⟨.polynomial 57, [11], ⟨13, true, (400689/1000000)⟩⟩]
def state18 : List Endpoint := [⟨13, true, (400689/1000000)⟩, ⟨237, true, (6761/50000)⟩, ⟨248, true, (3721/25000)⟩, ⟨134, true, (54351/100000)⟩, ⟨259, true, (1881/4000)⟩, ⟨256, true, (95659/250000)⟩, ⟨256, false, (531641/1000000)⟩, ⟨246, true, (205123/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,2,4), 7, 5,1, false⟩, [53, 26, 74, 23, 12, 33, 60], ⟨157, true, (133897/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,6, false⟩, [54, 27, 75, 24, 74, 6, 44], ⟨567, true, (28737/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [55, 28, 76, 25, 34, 6, 59], ⟨579, true, (203177/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [55, 67, 73, 32, 22, 4, 64], ⟨367, true, (114683/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [55, 28, 76, 77, 78, 63, 22], ⟨467, true, (111363/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,2, false⟩, [55, 41, 75, 78, 19, 18], ⟨26, true, (21373/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,3, false⟩, [55, 31, 72, 13, 33, 17], ⟨236, true, (189879/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,1, true⟩, [55, 31, 73, 12, 56, 67], ⟨146, false, (366113/1000000)⟩⟩]
def state19 : List Endpoint := [⟨146, false, (366113/1000000)⟩, ⟨236, true, (189879/1000000)⟩, ⟨26, true, (21373/200000)⟩, ⟨467, true, (111363/1000000)⟩, ⟨367, true, (114683/1000000)⟩, ⟨579, true, (203177/1000000)⟩, ⟨567, true, (28737/200000)⟩, ⟨157, true, (133897/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 2,4, false⟩, [56, 7, 43, 75, 76, 17], ⟨247, true, (148883/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,1, false⟩, [57, 8, 44, 76, 57], ⟨127, false, (59817/125000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [58, 9, 45, 77, 37, 73, 13], ⟨347, true, (87707/500000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 4,8, true⟩, [17, 9, 33, 78, 13, 69, 41], ⟨478, true, (152417/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 1,9, true⟩, [18, 10, 34, 79, 77, 68, 67], ⟨179, true, (143269/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,4, true⟩, [3, 47, 35, 79, 62, 21], ⟨246, false, (71031/125000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,1, false⟩, [4, 48, 36, 80, 47, 13], ⟨156, true, (219787/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,9, false⟩, [5, 49, 37, 81, 19, 71, 12], ⟨569, true, (99299/500000)⟩⟩]
def state20 : List Endpoint := [⟨569, true, (99299/500000)⟩, ⟨156, true, (219787/1000000)⟩, ⟨246, false, (71031/125000)⟩, ⟨179, true, (143269/1000000)⟩, ⟨478, true, (152417/1000000)⟩, ⟨347, true, (87707/500000)⟩, ⟨127, false, (59817/125000)⟩, ⟨247, true, (148883/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 2,1, true⟩, [60, 13, 77, 32, 27, 49, 81], ⟨127, true, (362977/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,6, true⟩, [61, 14, 78, 33, 10, 22, 81], ⟨267, true, (4841/31250)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [62, 15, 79, 34, 80, 3, 73], ⟨167, true, (108659/1000000)⟩⟩, ⟨.polynomial 36, [17, 0], ⟨125, true, (379597/500000)⟩⟩, ⟨.polynomial 63, [43, 94, 11], ⟨24, true, (455287/1000000)⟩⟩, ⟨.polynomial 58, [15, 91, 85], ⟨29, true, (58573/200000)⟩⟩, ⟨.polynomial 39, [95, 92, 6], ⟨59, true, (192299/500000)⟩⟩, ⟨.polynomial 40, [95, 94, 4], ⟨17, true, (294659/1000000)⟩⟩]
def state21 : List Endpoint := [⟨17, true, (294659/1000000)⟩, ⟨59, true, (192299/500000)⟩, ⟨29, true, (58573/200000)⟩, ⟨24, true, (455287/1000000)⟩, ⟨125, true, (379597/500000)⟩, ⟨167, true, (108659/1000000)⟩, ⟨267, true, (4841/31250)⟩, ⟨127, true, (362977/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨17, true, (294659/1000000)⟩, ⟨59, true, (192299/500000)⟩, ⟨29, true, (58573/200000)⟩, ⟨24, true, (455287/1000000)⟩, ⟨125, true, (379597/500000)⟩, ⟨167, true, (108659/1000000)⟩, ⟨267, true, (4841/31250)⟩, ⟨127, true, (362977/1000000)⟩, ⟨156, true, (219787/1000000)⟩, ⟨246, false, (71031/125000)⟩, ⟨179, true, (143269/1000000)⟩, ⟨478, true, (152417/1000000)⟩, ⟨347, true, (87707/500000)⟩, ⟨127, false, (59817/125000)⟩, ⟨247, true, (148883/1000000)⟩, ⟨146, false, (366113/1000000)⟩, ⟨236, true, (189879/1000000)⟩, ⟨467, true, (111363/1000000)⟩, ⟨367, true, (114683/1000000)⟩, ⟨579, true, (203177/1000000)⟩, ⟨567, true, (28737/200000)⟩, ⟨157, true, (133897/500000)⟩, ⟨13, true, (400689/1000000)⟩, ⟨237, true, (6761/50000)⟩, ⟨248, true, (3721/25000)⟩, ⟨25, true, (234951/500000)⟩, ⟨357, true, (135981/1000000)⟩, ⟨137, true, (153331/1000000)⟩, ⟨147, true, (223317/1000000)⟩, ⟨57, true, (81749/500000)⟩, ⟨234, true, (140339/1000000)⟩, ⟨456, true, (130661/1000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨128, false, (26152696417/31500500000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨29, false, (141943953/251000000)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 38, 40, 41, 42, 44, 51, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 64, [16, 54, 50], ⟨123, true, (375879/1000000)⟩⟩, ⟨.polynomial 0, [15, 8, 29], ⟨124, true, (735177/1000000)⟩⟩, ⟨.polynomial 65, [16, 8, 19], ⟨246, true, (207579/500000)⟩⟩, ⟨.polynomial 66, [39, 57, 11], ⟨256, false, (526543/1000000)⟩⟩, ⟨.polynomial 41, [40, 59, 11], ⟨157, false, (383353/1000000)⟩⟩, ⟨.polynomial 42, [18, 59, 10], ⟨267, false, (276877/1000000)⟩⟩, ⟨.polynomial 43, [18, 33, 34], ⟨134, true, (276031/500000)⟩⟩, ⟨.polynomial 67, [19, 25, 24], ⟨346, true, (20073/50000)⟩⟩]
def state22 : List Endpoint := [⟨346, true, (20073/50000)⟩, ⟨134, true, (276031/500000)⟩, ⟨267, false, (276877/1000000)⟩, ⟨157, false, (383353/1000000)⟩, ⟨256, false, (526543/1000000)⟩, ⟨246, true, (207579/500000)⟩, ⟨124, true, (735177/1000000)⟩, ⟨123, true, (375879/1000000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 45, [25, 19, 50], ⟨468, true, (17839/50000)⟩⟩, ⟨.polynomial 46, [34, 67, 11, 70, 47], ⟨26, true, (53741/500000)⟩⟩, ⟨.polynomial 47, [40, 14, 9, 66, 47], ⟨235, true, (9523/50000)⟩⟩, ⟨.polynomial 1, [10, 35, 68, 9, 45], ⟨234, true, (74869/500000)⟩⟩, ⟨.polynomial 2, [68, 19, 10, 67, 48], ⟨247, true, (150943/1000000)⟩⟩, ⟨.polynomial 48, [11, 18, 67, 41, 26], ⟨146, true, (210333/1000000)⟩⟩, ⟨.polynomial 49, [18, 19, 68, 35, 27], ⟨156, true, (22443/100000)⟩⟩, ⟨.polynomial 68, [12, 65, 69, 7, 30], ⟨236, true, (207437/1000000)⟩⟩]
def state23 : List Endpoint := [⟨236, true, (207437/1000000)⟩, ⟨156, true, (22443/100000)⟩, ⟨146, true, (210333/1000000)⟩, ⟨247, true, (150943/1000000)⟩, ⟨234, true, (74869/500000)⟩, ⟨235, true, (9523/50000)⟩, ⟨26, true, (53741/500000)⟩, ⟨468, true, (17839/50000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 50, [45, 23, 16, 71, 11], ⟨27, true, (22629/100000)⟩⟩, ⟨.polynomial 59, [72, 22, 24, 37, 12], ⟨267, true, (20301/125000)⟩⟩, ⟨.polynomial 10, [74, 18, 66, 1, 22, 80, 55], ⟨57, true, (83227/500000)⟩⟩, ⟨.polynomial 60, [41, 6, 46, 22, 19, 7, 56], ⟨37, true, (49747/250000)⟩⟩, ⟨.polynomial 69, [6, 75, 25, 76, 37, 24, 16], ⟨147, true, (115437/500000)⟩⟩, ⟨.polynomial 16, [25, 70, 65, 44, 74, 47, 56], ⟨137, true, (160851/1000000)⟩⟩, ⟨.polynomial 17, [10, 43, 15, 77, 21, 69, 59], ⟨357, true, (9013/62500)⟩⟩, ⟨.polynomial 53, [12, 33, 27, 72, 22, 42, 56], ⟨279, true, (198817/1000000)⟩⟩]
def state24 : List Endpoint := [⟨279, true, (198817/1000000)⟩, ⟨357, true, (9013/62500)⟩, ⟨137, true, (160851/1000000)⟩, ⟨147, true, (115437/500000)⟩, ⟨37, true, (49747/250000)⟩, ⟨57, true, (83227/500000)⟩, ⟨267, true, (20301/125000)⟩, ⟨27, true, (22629/100000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨279, true, (198817/1000000)⟩, ⟨357, true, (9013/62500)⟩, ⟨137, true, (160851/1000000)⟩, ⟨147, true, (115437/500000)⟩, ⟨37, true, (49747/250000)⟩, ⟨57, true, (83227/500000)⟩, ⟨267, true, (20301/125000)⟩, ⟨27, true, (22629/100000)⟩, ⟨236, true, (207437/1000000)⟩, ⟨156, true, (22443/100000)⟩, ⟨247, true, (150943/1000000)⟩, ⟨234, true, (74869/500000)⟩, ⟨235, true, (9523/50000)⟩, ⟨26, true, (53741/500000)⟩, ⟨468, true, (17839/50000)⟩, ⟨267, false, (276877/1000000)⟩, ⟨59, true, (192299/500000)⟩, ⟨125, true, (379597/500000)⟩, ⟨167, true, (108659/1000000)⟩, ⟨127, true, (362977/1000000)⟩, ⟨246, false, (71031/125000)⟩, ⟨347, true, (87707/500000)⟩, ⟨579, true, (203177/1000000)⟩, ⟨567, true, (28737/200000)⟩, ⟨456, true, (130661/1000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨128, false, (26152696417/31500500000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨29, false, (141943953/251000000)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 18, 25, 28, 29, 31, 33, 36, 43, 44, 55, 56, 57, 58, 59, 60, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.polynomial 24, [8, 46, 42], ⟨123, true, (393437/1000000)⟩⟩, ⟨.polynomial 61, [11, 20, 4], ⟨124, true, (372397/500000)⟩⟩, ⟨.polynomial 26, [31, 48, 11], ⟨256, false, (5219/10000)⟩⟩, ⟨.polynomial 28, [50, 9, 26], ⟨256, true, (399093/1000000)⟩⟩, ⟨.polynomial 29, [51, 4, 26], ⟨259, true, (247497/500000)⟩⟩, ⟨.polynomial 30, [51, 11, 23], ⟨127, true, (364067/1000000)⟩⟩, ⟨.polynomial 56, [27, 8, 9], ⟨134, true, (567139/1000000)⟩⟩, ⟨.polynomial 33, [21, 27], ⟨248, true, (79299/500000)⟩⟩]
def state25 : List Endpoint := [⟨248, true, (79299/500000)⟩, ⟨134, true, (567139/1000000)⟩, ⟨127, true, (364067/1000000)⟩, ⟨259, true, (247497/500000)⟩, ⟨256, true, (399093/1000000)⟩, ⟨256, false, (5219/10000)⟩, ⟨124, true, (372397/500000)⟩, ⟨123, true, (393437/1000000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 34, [16, 23], ⟨237, true, (151293/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,6, false⟩, [42, 19, 63, 16, 62, 5, 33], ⟨567, true, (146607/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [43, 20, 64, 17, 26, 5, 47], ⟨579, true, (210971/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [43, 55, 61, 24, 15, 2, 52], ⟨367, true, (7501/62500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [43, 21, 64, 65, 66, 51, 15], ⟨467, true, (28107/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,4, true⟩, [43, 16, 7, 23, 43], ⟨247, false, (140777/500000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 5,1, false⟩, [34, 1, 20, 24, 31, 54, 23], ⟨157, true, (55217/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 2,3, false⟩, [44, 24, 61, 11, 27, 14], ⟨236, true, (104089/500000)⟩⟩]
def state26 : List Endpoint := [⟨236, true, (104089/500000)⟩, ⟨157, true, (55217/200000)⟩, ⟨247, false, (140777/500000)⟩, ⟨467, true, (28107/250000)⟩, ⟨367, true, (7501/62500)⟩, ⟨579, true, (210971/1000000)⟩, ⟨567, true, (146607/1000000)⟩, ⟨237, true, (151293/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(2,5,1), 6, 4,1, true⟩, [45, 25, 62, 12, 46, 56], ⟨146, false, (348927/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,4, false⟩, [46, 2, 11, 64, 65, 15], ⟨247, true, (152217/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,1, false⟩, [47, 3, 12, 65, 47], ⟨127, false, (94049/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [48, 4, 13, 66, 30, 62, 12], ⟨347, true, (18129/100000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 4,8, true⟩, [17, 10, 26, 67, 12, 58, 34], ⟨478, true, (158431/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 1,9, true⟩, [18, 11, 27, 68, 66, 57, 56], ⟨179, true, (145249/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,4, true⟩, [3, 40, 28, 68, 52, 8], ⟨246, false, (556303/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,1, false⟩, [4, 41, 29, 69, 40, 8], ⟨156, true, (230027/1000000)⟩⟩]
def state27 : List Endpoint := [⟨156, true, (230027/1000000)⟩, ⟨246, false, (556303/1000000)⟩, ⟨179, true, (145249/1000000)⟩, ⟨478, true, (158431/1000000)⟩, ⟨347, true, (18129/100000)⟩, ⟨127, false, (94049/200000)⟩, ⟨247, true, (152217/1000000)⟩, ⟨146, false, (348927/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 5,9, false⟩, [5, 42, 30, 70, 19, 60, 13], ⟨569, true, (209219/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 1,9, true⟩, [6, 43, 31, 71, 70, 3], ⟨169, true, (46597/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,1, true⟩, [51, 15, 67, 27, 25, 43, 71], ⟨127, true, (37037/100000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,6, true⟩, [52, 16, 68, 28, 11, 23, 71], ⟨267, true, (6523/40000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [53, 17, 69, 29, 70, 4, 2], ⟨167, true, (109961/1000000)⟩⟩, ⟨.polynomial 36, [19, 0], ⟨125, true, (381709/500000)⟩⟩, ⟨.polynomial 39, [83, 80, 5], ⟨59, true, (395219/1000000)⟩⟩, ⟨.polynomial 40, [83, 82, 2], ⟨17, true, (295961/1000000)⟩⟩]
def state28 : List Endpoint := [⟨17, true, (295961/1000000)⟩, ⟨59, true, (395219/1000000)⟩, ⟨125, true, (381709/500000)⟩, ⟨167, true, (109961/1000000)⟩, ⟨267, true, (6523/40000)⟩, ⟨127, true, (37037/100000)⟩, ⟨169, true, (46597/500000)⟩, ⟨569, true, (209219/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨17, true, (295961/1000000)⟩, ⟨59, true, (395219/1000000)⟩, ⟨125, true, (381709/500000)⟩, ⟨167, true, (109961/1000000)⟩, ⟨267, true, (6523/40000)⟩, ⟨127, true, (37037/100000)⟩, ⟨169, true, (46597/500000)⟩, ⟨156, true, (230027/1000000)⟩, ⟨246, false, (556303/1000000)⟩, ⟨179, true, (145249/1000000)⟩, ⟨478, true, (158431/1000000)⟩, ⟨347, true, (18129/100000)⟩, ⟨127, false, (94049/200000)⟩, ⟨247, true, (152217/1000000)⟩, ⟨146, false, (348927/1000000)⟩, ⟨236, true, (104089/500000)⟩, ⟨157, true, (55217/200000)⟩, ⟨467, true, (28107/250000)⟩, ⟨367, true, (7501/62500)⟩, ⟨579, true, (210971/1000000)⟩, ⟨567, true, (146607/1000000)⟩, ⟨237, true, (151293/1000000)⟩, ⟨248, true, (79299/500000)⟩, ⟨357, true, (9013/62500)⟩, ⟨137, true, (160851/1000000)⟩, ⟨147, true, (115437/500000)⟩, ⟨57, true, (83227/500000)⟩, ⟨234, true, (74869/500000)⟩, ⟨456, true, (130661/1000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨128, false, (26152696417/31500500000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 33, 34, 35, 37, 43, 56, 57, 58, 59, 60, 61, 62, 63, 65, 66, 68, 69, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.polynomial 64, [15, 46, 43], ⟨123, true, (197089/500000)⟩⟩, ⟨.polynomial 0, [14, 6, 26], ⟨124, true, (753461/1000000)⟩⟩, ⟨.polynomial 65, [15, 6, 19], ⟨246, true, (10693/25000)⟩⟩, ⟨.polynomial 66, [36, 49, 10], ⟨256, false, (516303/1000000)⟩⟩, ⟨.polynomial 41, [37, 51, 9], ⟨157, false, (9399/25000)⟩⟩, ⟨.polynomial 70, [51, 50, 11], ⟨129, true, (139597/500000)⟩⟩, ⟨.polynomial 43, [17, 30, 31], ⟨134, true, (114603/200000)⟩⟩, ⟨.polynomial 67, [18, 25, 24], ⟨346, true, (206867/500000)⟩⟩]
def state29 : List Endpoint := [⟨346, true, (206867/500000)⟩, ⟨134, true, (114603/200000)⟩, ⟨129, true, (139597/500000)⟩, ⟨157, false, (9399/25000)⟩, ⟨256, false, (516303/1000000)⟩, ⟨246, true, (10693/25000)⟩, ⟨124, true, (753461/1000000)⟩, ⟨123, true, (197089/500000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 45, [25, 18, 45], ⟨468, true, (363859/1000000)⟩⟩, ⟨.polynomial 47, [36, 11, 8, 57, 43], ⟨235, true, (202677/1000000)⟩⟩, ⟨.polynomial 1, [9, 32, 59, 8, 41], ⟨234, true, (159699/1000000)⟩⟩, ⟨.polynomial 2, [59, 16, 9, 58, 44], ⟨247, true, (9649/62500)⟩⟩, ⟨.polynomial 48, [10, 15, 58, 37, 24], ⟨146, true, (221847/1000000)⟩⟩, ⟨.polynomial 49, [15, 16, 59, 29, 25], ⟨156, true, (233117/1000000)⟩⟩, ⟨.polynomial 71, [60, 23, 8, 17, 26], ⟨169, true, (94011/1000000)⟩⟩, ⟨.polynomial 68, [12, 58, 61, 7, 29], ⟨236, true, (224273/1000000)⟩⟩]
def state30 : List Endpoint := [⟨236, true, (224273/1000000)⟩, ⟨169, true, (94011/1000000)⟩, ⟨156, true, (233117/1000000)⟩, ⟨146, true, (221847/1000000)⟩, ⟨247, true, (9649/62500)⟩, ⟨234, true, (159699/1000000)⟩, ⟨235, true, (202677/1000000)⟩, ⟨468, true, (363859/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 50, [42, 21, 16, 63, 11], ⟨27, true, (237189/1000000)⟩⟩, ⟨.polynomial 59, [64, 20, 22, 37, 12], ⟨267, true, (171627/1000000)⟩⟩, ⟨.polynomial 10, [66, 18, 59, 1, 20, 72, 52], ⟨57, true, (42169/250000)⟩⟩, ⟨.polynomial 69, [6, 66, 22, 67, 36, 21, 15], ⟨147, true, (120209/500000)⟩⟩, ⟨.polynomial 16, [22, 62, 58, 41, 14, 43, 52], ⟨137, true, (166443/1000000)⟩⟩, ⟨.polynomial 72, [23, 38, 26, 49, 68, 8, 29], ⟨157, true, (278363/1000000)⟩⟩, ⟨.polynomial 17, [11, 0, 15, 69, 21, 62, 56], ⟨357, true, (153341/1000000)⟩⟩, ⟨.polynomial 53, [13, 32, 25, 65, 22, 42, 53], ⟨279, true, (209467/1000000)⟩⟩]
def state31 : List Endpoint := [⟨279, true, (209467/1000000)⟩, ⟨357, true, (153341/1000000)⟩, ⟨157, true, (278363/1000000)⟩, ⟨137, true, (166443/1000000)⟩, ⟨147, true, (120209/500000)⟩, ⟨57, true, (42169/250000)⟩, ⟨267, true, (171627/1000000)⟩, ⟨27, true, (237189/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨279, true, (209467/1000000)⟩, ⟨357, true, (153341/1000000)⟩, ⟨137, true, (166443/1000000)⟩, ⟨147, true, (120209/500000)⟩, ⟨57, true, (42169/250000)⟩, ⟨267, true, (171627/1000000)⟩, ⟨27, true, (237189/1000000)⟩, ⟨236, true, (224273/1000000)⟩, ⟨169, true, (94011/1000000)⟩, ⟨156, true, (233117/1000000)⟩, ⟨247, true, (9649/62500)⟩, ⟨234, true, (159699/1000000)⟩, ⟨468, true, (363859/1000000)⟩, ⟨59, true, (395219/1000000)⟩, ⟨125, true, (381709/500000)⟩, ⟨167, true, (109961/1000000)⟩, ⟨127, true, (37037/100000)⟩, ⟨246, false, (556303/1000000)⟩, ⟨347, true, (18129/100000)⟩, ⟨579, true, (210971/1000000)⟩, ⟨567, true, (146607/1000000)⟩, ⟨456, true, (130661/1000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨128, false, (26152696417/31500500000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 25, 26, 27, 29, 32, 35, 43, 44, 52, 53, 54, 55, 57, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 24, [7, 37, 34], ⟨123, true, (410273/1000000)⟩⟩, ⟨.polynomial 61, [11, 17, 4], ⟨124, true, (191293/250000)⟩⟩, ⟨.polynomial 26, [27, 39, 11], ⟨256, false, (513213/1000000)⟩⟩, ⟨.polynomial 28, [41, 8, 23], ⟨256, true, (205617/500000)⟩⟩, ⟨.polynomial 29, [42, 4, 23], ⟨259, true, (256719/500000)⟩⟩, ⟨.polynomial 30, [42, 10, 20], ⟨127, true, (93647/250000)⟩⟩, ⟨.polynomial 73, [43, 42, 14], ⟨129, true, (280011/1000000)⟩⟩, ⟨.polynomial 56, [25, 9, 10], ⟨134, true, (588151/1000000)⟩⟩]
def state32 : List Endpoint := [⟨134, true, (588151/1000000)⟩, ⟨129, true, (280011/1000000)⟩, ⟨127, true, (93647/250000)⟩, ⟨259, true, (256719/500000)⟩, ⟨256, true, (205617/500000)⟩, ⟨256, false, (513213/1000000)⟩, ⟨124, true, (191293/250000)⟩, ⟨123, true, (410273/1000000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 33, [20, 25], ⟨248, true, (82997/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,6, false⟩, [37, 19, 54, 15, 53, 5, 30], ⟨567, true, (74419/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [38, 20, 55, 16, 23, 5, 40], ⟨579, true, (217287/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [38, 20, 54, 55, 56, 42, 14], ⟨467, true, (28443/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,4, true⟩, [38, 15, 6, 22, 38], ⟨247, false, (261489/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 5,1, false⟩, [30, 1, 18, 23, 27, 45, 22], ⟨157, true, (71199/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,4, false⟩, [39, 0, 8, 52, 53, 12], ⟨247, true, (156489/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,5, true⟩, [40, 1, 9, 53, 40], ⟨257, false, (89973/500000)⟩⟩]
def state33 : List Endpoint := [⟨257, false, (89973/500000)⟩, ⟨247, true, (156489/1000000)⟩, ⟨157, true, (71199/250000)⟩, ⟨247, false, (261489/1000000)⟩, ⟨467, true, (28443/250000)⟩, ⟨579, true, (217287/1000000)⟩, ⟨567, true, (74419/500000)⟩, ⟨248, true, (82997/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 2,1, false⟩, [41, 2, 10, 54, 41], ⟨127, false, (230767/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [42, 3, 11, 55, 28, 52, 9], ⟨347, true, (18727/100000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,1, true⟩, [43, 4, 12, 56, 44, 50], ⟨147, false, (166541/500000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 1,9, true⟩, [16, 9, 24, 57, 12, 48, 27], ⟨179, true, (73709/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,4, true⟩, [3, 35, 25, 57, 46, 7], ⟨246, false, (8496/15625)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,5, true⟩, [4, 36, 26, 58, 46, 5], ⟨256, false, (126623/250000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,1, false⟩, [5, 37, 27, 59, 36, 8], ⟨156, true, (29909/125000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,9, false⟩, [6, 38, 28, 60, 18, 52, 12], ⟨569, true, (218213/1000000)⟩⟩]
def state34 : List Endpoint := [⟨569, true, (218213/1000000)⟩, ⟨156, true, (29909/125000)⟩, ⟨256, false, (126623/250000)⟩, ⟨246, false, (8496/15625)⟩, ⟨179, true, (73709/500000)⟩, ⟨147, false, (166541/500000)⟩, ⟨347, true, (18727/100000)⟩, ⟨127, false, (230767/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 1,9, true⟩, [7, 39, 29, 61, 17, 4], ⟨169, true, (96417/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,1, true⟩, [47, 14, 58, 26, 24, 39, 18], ⟨127, true, (47163/125000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [48, 15, 59, 27, 60, 3, 1], ⟨167, true, (111761/1000000)⟩⟩, ⟨.polynomial 36, [17, 0], ⟨125, true, (767449/1000000)⟩⟩, ⟨.polynomial 39, [72, 69, 4], ⟨59, true, (404213/1000000)⟩⟩, ⟨.polynomial 40, [72, 71, 2], ⟨17, true, (297761/1000000)⟩⟩, ⟨.polynomial 0, [15, 4, 33], ⟨124, true, (774211/1000000)⟩⟩, ⟨.polynomial 41, [56, 69, 5], ⟨157, false, (184513/500000)⟩⟩]
def state35 : List Endpoint := [⟨157, false, (184513/500000)⟩, ⟨124, true, (774211/1000000)⟩, ⟨17, true, (297761/1000000)⟩, ⟨59, true, (404213/1000000)⟩, ⟨125, true, (767449/1000000)⟩, ⟨167, true, (111761/1000000)⟩, ⟨127, true, (47163/125000)⟩, ⟨169, true, (96417/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨157, false, (184513/500000)⟩, ⟨124, true, (774211/1000000)⟩, ⟨17, true, (297761/1000000)⟩, ⟨59, true, (404213/1000000)⟩, ⟨125, true, (767449/1000000)⟩, ⟨167, true, (111761/1000000)⟩, ⟨127, true, (47163/125000)⟩, ⟨169, true, (96417/1000000)⟩, ⟨256, false, (126623/250000)⟩, ⟨246, false, (8496/15625)⟩, ⟨179, true, (73709/500000)⟩, ⟨147, false, (166541/500000)⟩, ⟨347, true, (18727/100000)⟩, ⟨127, false, (230767/500000)⟩, ⟨157, true, (71199/250000)⟩, ⟨467, true, (28443/250000)⟩, ⟨579, true, (217287/1000000)⟩, ⟨567, true, (74419/500000)⟩, ⟨248, true, (82997/500000)⟩, ⟨123, true, (410273/1000000)⟩, ⟨137, true, (166443/1000000)⟩, ⟨147, true, (120209/500000)⟩, ⟨57, true, (42169/250000)⟩, ⟨234, true, (159699/1000000)⟩, ⟨456, true, (130661/1000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨128, false, (26152696417/31500500000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 18, 20, 21, 22, 23, 31, 34, 35, 36, 43, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 68, 69, 70, 71, 72, 75, 76, 77] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 70, [39, 38, 7], ⟨129, true, (282417/1000000)⟩⟩, ⟨.polynomial 43, [13, 21, 22], ⟨134, true, (594131/1000000)⟩⟩, ⟨.polynomial 47, [25, 6, 21, 43, 31], ⟨235, true, (107519/500000)⟩⟩, ⟨.polynomial 1, [22, 21, 45, 4, 30], ⟨234, true, (168753/1000000)⟩⟩, ⟨.polynomial 2, [45, 10, 5, 44, 32], ⟨247, true, (15801/100000)⟩⟩, ⟨.polynomial 48, [6, 10, 44, 26, 18], ⟨146, true, (2949/12500)⟩⟩, ⟨.polynomial 49, [10, 11, 45, 20, 19], ⟨156, true, (9729/40000)⟩⟩, ⟨.polynomial 71, [46, 17, 6, 12, 20], ⟨169, true, (24523/250000)⟩⟩]
def state36 : List Endpoint := [⟨169, true, (24523/250000)⟩, ⟨156, true, (9729/40000)⟩, ⟨146, true, (2949/12500)⟩, ⟨247, true, (15801/100000)⟩, ⟨234, true, (168753/1000000)⟩, ⟨235, true, (107519/500000)⟩, ⟨134, true, (594131/1000000)⟩, ⟨129, true, (282417/1000000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 50, [30, 14, 10, 48, 8], ⟨27, true, (247499/1000000)⟩⟩, ⟨.polynomial 74, [4, 14, 15, 24, 20], ⟨267, true, (36379/200000)⟩⟩, ⟨.polynomial 69, [4, 50, 15, 51, 25, 14, 18], ⟨147, true, (251161/1000000)⟩⟩, ⟨.polynomial 72, [15, 26, 17, 35, 51, 5, 20], ⟨157, true, (72899/250000)⟩⟩, ⟨.polynomial 17, [8, 0, 10, 52, 31, 46, 41], ⟨357, true, (162713/1000000)⟩⟩, ⟨.polynomial 53, [10, 23, 17, 49, 32, 29, 39], ⟨279, true, (43861/200000)⟩⟩, ⟨.polynomial 61, [9, 20, 3], ⟨124, true, (31459/40000)⟩⟩, ⟨.polynomial 26, [43, 54, 8], ⟨256, false, (100621/200000)⟩⟩]
def state37 : List Endpoint := [⟨256, false, (100621/200000)⟩, ⟨124, true, (31459/40000)⟩, ⟨279, true, (43861/200000)⟩, ⟨357, true, (162713/1000000)⟩, ⟨157, true, (72899/250000)⟩, ⟨147, true, (251161/1000000)⟩, ⟨267, true, (36379/200000)⟩, ⟨27, true, (247499/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 28, [56, 6, 33], ⟨256, true, (423733/1000000)⟩⟩, ⟨.polynomial 29, [57, 3, 33], ⟨259, true, (66199/125000)⟩⟩, ⟨.polynomial 30, [57, 8, 23], ⟨127, true, (12083/31250)⟩⟩, ⟨.polynomial 73, [58, 57, 11], ⟨129, true, (71023/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,6, false⟩, [51, 15, 65, 11, 64, 3, 44], ⟨567, true, (30217/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [52, 16, 66, 12, 24, 3, 54], ⟨579, true, (27889/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [52, 15, 65, 66, 67, 56, 11], ⟨467, true, (57643/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,4, true⟩, [52, 12, 4, 18, 52], ⟨247, false, (119339/500000)⟩⟩]
def state38 : List Endpoint := [⟨247, false, (119339/500000)⟩, ⟨467, true, (57643/500000)⟩, ⟨579, true, (27889/125000)⟩, ⟨567, true, (30217/200000)⟩, ⟨129, true, (71023/250000)⟩, ⟨127, true, (12083/31250)⟩, ⟨259, true, (66199/125000)⟩, ⟨256, true, (423733/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨247, false, (119339/500000)⟩, ⟨467, true, (57643/500000)⟩, ⟨579, true, (27889/125000)⟩, ⟨567, true, (30217/200000)⟩, ⟨129, true, (71023/250000)⟩, ⟨127, true, (12083/31250)⟩, ⟨256, true, (423733/1000000)⟩, ⟨256, false, (100621/200000)⟩, ⟨124, true, (31459/40000)⟩, ⟨357, true, (162713/1000000)⟩, ⟨147, true, (251161/1000000)⟩, ⟨267, true, (36379/200000)⟩, ⟨169, true, (24523/250000)⟩, ⟨156, true, (9729/40000)⟩, ⟨247, true, (15801/100000)⟩, ⟨125, true, (767449/1000000)⟩, ⟨167, true, (111761/1000000)⟩, ⟨246, false, (8496/15625)⟩, ⟨456, true, (130661/1000000)⟩, ⟨359, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨159, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 13, 14, 16, 17, 19, 28, 29, 33, 48, 49, 52, 53, 54, 56, 58, 59, 60, 61, 63, 64, 65, 67, 68, 69] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 2,5, true⟩, [21, 10, 5, 14, 30, 20], ⟨257, false, (157679/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 5,1, false⟩, [18, 2, 12, 15, 16, 26, 14], ⟨157, true, (147413/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,1, true⟩, [22, 15, 30, 8, 23, 27], ⟨146, false, (80799/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,4, false⟩, [23, 1, 8, 32, 33, 11], ⟨247, true, (4029/25000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,1, false⟩, [24, 2, 9, 33, 24], ⟨127, false, (28219/62500)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,1, true⟩, [25, 3, 10, 34, 26, 30], ⟨147, false, (19919/62500)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 5,1, true⟩, [26, 4, 11, 35, 26], ⟨157, false, (179837/500000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 1,9, true⟩, [14, 10, 18, 36, 11, 30, 19], ⟨179, true, (151327/1000000)⟩⟩]
def state39 : List Endpoint := [⟨179, true, (151327/1000000)⟩, ⟨157, false, (179837/500000)⟩, ⟨147, false, (19919/62500)⟩, ⟨127, false, (28219/62500)⟩, ⟨247, true, (4029/25000)⟩, ⟨146, false, (80799/250000)⟩, ⟨157, true, (147413/500000)⟩, ⟨257, false, (157679/1000000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 2,4, true⟩, [3, 24, 19, 36, 29, 8], ⟨246, false, (528159/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,5, true⟩, [4, 25, 20, 37, 29, 8], ⟨256, false, (98233/200000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,1, false⟩, [5, 26, 21, 38, 25, 8], ⟨156, true, (125347/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,7, false⟩, [6, 27, 22, 39, 40, 4], ⟨567, false, (173539/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 1,9, true⟩, [7, 28, 23, 40, 16, 4], ⟨169, true, (101491/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [32, 15, 39, 22, 40, 2, 0], ⟨167, true, (114311/1000000)⟩⟩, ⟨.polynomial 65, [10, 25, 15], ⟨246, true, (458341/1000000)⟩⟩, ⟨.polynomial 41, [44, 20, 13], ⟨125, true, (387241/500000)⟩⟩]
def state40 : List Endpoint := [⟨125, true, (387241/500000)⟩, ⟨246, true, (458341/1000000)⟩, ⟨167, true, (114311/1000000)⟩, ⟨169, true, (101491/1000000)⟩, ⟨567, false, (173539/1000000)⟩, ⟨156, true, (125347/500000)⟩, ⟨256, false, (98233/200000)⟩, ⟨246, false, (528159/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 75, [45, 27, 19], ⟨256, true, (21299/50000)⟩⟩, ⟨.polynomial 42, [45, 28, 3], ⟨127, true, (194603/500000)⟩⟩, ⟨.polynomial 42, [13, 46, 4], ⟨267, false, (244193/1000000)⟩⟩, ⟨.polynomial 76, [4, 5, 47, 20, 16], ⟨267, true, (48821/250000)⟩⟩, ⟨.polynomial 76, [5, 6, 48, 21, 1], ⟨146, true, (258463/1000000)⟩⟩, ⟨.polynomial 77, [4, 7, 49, 24, 2], ⟨156, true, (64237/250000)⟩⟩, ⟨.polynomial 78, [51, 23, 2, 46, 10], ⟨247, true, (33287/200000)⟩⟩, ⟨.polynomial 74, [0, 9, 5, 24, 17], ⟨267, true, (50121/250000)⟩⟩]
def state41 : List Endpoint := [⟨267, true, (50121/250000)⟩, ⟨247, true, (33287/200000)⟩, ⟨156, true, (64237/250000)⟩, ⟨146, true, (258463/1000000)⟩, ⟨267, true, (48821/250000)⟩, ⟨267, false, (244193/1000000)⟩, ⟨127, true, (194603/500000)⟩, ⟨256, true, (21299/50000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨267, true, (50121/250000)⟩, ⟨247, true, (33287/200000)⟩, ⟨156, true, (64237/250000)⟩, ⟨146, true, (258463/1000000)⟩, ⟨127, true, (194603/500000)⟩, ⟨125, true, (387241/500000)⟩, ⟨167, true, (114311/1000000)⟩, ⟨256, false, (98233/200000)⟩, ⟨246, false, (528159/1000000)⟩, ⟨467, true, (57643/500000)⟩, ⟨456, true, (130661/1000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 6, 8, 10, 14, 15, 25, 42, 44, 45, 46, 48, 49, 52, 53, 54, 55, 56, 57] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.polynomial 69, [3, 17, 6, 18, 9, 5, 7], ⟨147, true, (134059/500000)⟩⟩, ⟨.polynomial 72, [6, 10, 5, 11, 18, 4, 9], ⟨157, true, (310849/1000000)⟩⟩, ⟨.polynomial 25, [14, 18, 5], ⟨246, false, (65629/125000)⟩⟩, ⟨.polynomial 61, [4, 7, 2], ⟨124, true, (823759/1000000)⟩⟩, ⟨.polynomial 27, [21, 8, 2], ⟨125, true, (158611/200000)⟩⟩, ⟨.polynomial 30, [21, 5, 11], ⟨127, true, (81559/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [19, 8, 25, 26, 27, 20, 5], ⟨467, true, (29419/250000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 5,1, false⟩, [4, 0, 7, 8, 2, 22, 9], ⟨157, true, (315873/1000000)⟩⟩]
def state42 : List Endpoint := [⟨157, true, (315873/1000000)⟩, ⟨467, true, (29419/250000)⟩, ⟨127, true, (81559/200000)⟩, ⟨125, true, (158611/200000)⟩, ⟨124, true, (823759/1000000)⟩, ⟨246, false, (65629/125000)⟩, ⟨157, true, (310849/1000000)⟩, ⟨147, true, (134059/500000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 2,4, false⟩, [19, 0, 2, 25, 26, 4], ⟨247, true, (169337/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,1, false⟩, [20, 1, 3, 26, 20], ⟨127, false, (430457/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,1, true⟩, [21, 2, 4, 27, 22, 25], ⟨147, false, (293519/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,7, false⟩, [1, 17, 11, 27, 2, 0], ⟨467, false, (10719/100000)⟩⟩]
def state43 : List Endpoint := [⟨467, false, (10719/100000)⟩, ⟨147, false, (293519/1000000)⟩, ⟨127, false, (430457/1000000)⟩, ⟨247, true, (169337/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : BoundsRpmppp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : False := by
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
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  have hkept22 := retain_endpoints hstate21 retainChecked22
  have hstate22 := replayWithCorners_sound hs hx hr hkept22 checked22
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
  have hkept32 := retain_endpoints hstate31 retainChecked32
  have hstate32 := replayWithCorners_sound hs hx hr hkept32 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hkept36 := retain_endpoints hstate35 retainChecked36
  have hstate36 := replayWithCorners_sound hs hx hr hkept36 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hkept39 := retain_endpoints hstate38 retainChecked39
  have hstate39 := replayWithCorners_sound hs hx hr hkept39 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hkept42 := retain_endpoints hstate41 retainChecked42
  have hstate42 := replayWithCorners_sound hs hx hr hkept42 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  exact false_of_endpoints (index := areaIndex (4,6,7))
    (l := 5) (u := 0) (low := (29419/250000)) (high := (10719/100000))
    hstate43 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : False := by
  have hbox := BoundsRpmppp.bounds_hold p hc  hAFP hAEQ hAPS hBEQ hBFQ
  exact Stage0.excluded p hc hbox hAFP hAEQ hAPS hBEQ hBFQ hBHP hBPS hCQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rpmpppmmp
