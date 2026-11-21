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

/-! The scalar contradiction of the HA/RE route Rpmppppmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rpmppppmm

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

def facts : List SFact := [Bracket.fact (9,2,7) true, Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (6,9,2) false, Bracket.fact (5,7,0) false, Bracket.fact (6,4,0) false, Bracket.fact (7,8,9) true, Bracket.fact (6,8,1) true, Bracket.fact (3,7,5) false, Bracket.fact (7,9,4) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,5) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) true, Bracket.fact (0,4,7) false, Bracket.fact (0,6,9) true, Bracket.fact (2,4,7) true, Bracket.fact (2,5,7) true, Bracket.fact (2,1,6) true, Bracket.fact (3,7,9) false, Bracket.fact (1,7,8) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : BoundsRpmppp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds true (Bracket.eval W (2,1,6)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) true :: Bracket.fact (0,4,7) false :: Bracket.fact (0,6,9) true :: Bracket.fact (2,4,7) true :: Bracket.fact (2,5,7) true :: Bracket.fact (2,1,6) true :: Bracket.fact (3,7,9) false :: Bracket.fact (1,7,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) true hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) false hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,9) true hAPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) true hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) true hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) false hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb17 := (Bracket.fact (5,7,0) false) :: (Bracket.fact (6,4,0) false) :: (Bracket.fact (7,8,9) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (3,7,5) false) :: (Bracket.fact (7,9,4) false) :: (Bracket.fact (2,7,8) false) :: (Bracket.fact (2,6,5) false) :: tb9
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central false, .hull 3, false, false⟩, ⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨4, .central true, .hull 2, .hull 4, false, false⟩, ⟨5, .hull 5, .central true, .hull 4, false, false⟩, ⟨7, .hull 4, .central false, .hull 2, false, true⟩, ⟨6, .hull 5, .central true, .hull 4, false, true⟩, ⟨0, .central false, .hull 4, .hull 5, false, false⟩, ⟨0, .hull 5, .central true, .hull 4, false, false⟩]) ht9 (by rfl)
  let tb20 := (Bracket.fact (6,9,8) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (6,9,2) false) :: tb17
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨1, .central false, .hull 5, .hull 6, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨3, .central false, .hull 3, .hull 4, false, false⟩]) ht17 (by rfl)
  have hf20 : SFact.Holds W (Bracket.fact (9,2,7) true) := by
    apply Bracket.fact_intro (9,2,7) true
    exact p.entry_cap_outside (k := 6) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb21 := (Bracket.fact (9,2,7) true) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  exact ht21

def seeds : List Endpoint := [⟨189, false, (6555732781369/10040000000000)⟩, ⟨158, false, (2071288247/2520040000)⟩, ⟨378, false, (193112761053/500000000000)⟩, ⟨139, false, (6629373901369/10040000000000)⟩, ⟨359, false, (189/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨17, false, (128252943/251000000)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (26405392173/31500500000)⟩, ⟨39, false, (52244304203/63001000000)⟩, ⟨38, false, (62423403/125500000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010428613/31500500000)⟩, ⟨29, false, (141943953/251000000)⟩, ⟨27, false, (2325597803561/5500000000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (32144831328029/125500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (22562911/50200000)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (279/1000)⟩, ⟨125, true, (3545337031073/10040000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (279/1000)⟩, ⟨124, true, (26908104513/55000000000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (5490071387/31500500000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (6555732781369/10040000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 1 8 9 true
              [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12])] ((6555732781369/10040000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (2071288247/2520040000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((2071288247/2520040000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,7,8) false (193112761053/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 3 7 8 false
              [(-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), (-1,[2, 9])] ((193112761053/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (6629373901369/10040000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((6629373901369/10040000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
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
    cap_seed hs (2,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((189/251))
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
    cap_seed hs (0,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,7) false (128252943/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 0 1 7 false
              [(1,[5, 8]), (-1,[0, 8])] ((128252943/251000000))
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
    cap_seed hs (0,3,9) true (52244304203/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((52244304203/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (62423403/125500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((62423403/125500000))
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
    cap_seed hs (0,2,9) true (141943953/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((141943953/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,7) true (2325597803561/5500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 0 2 7 true
              [(1,[1, 9]), (-1,[0, 1]), (1,[0, 8])] ((2325597803561/5500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,1) true (5983173/13805000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 0 2 1 true
              [(1,[1, 5]), (-1,[0, 1])] ((5983173/13805000))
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
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (3545337031073/10040000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-3545337031073/10040000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (26908104513/55000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-26908104513/55000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-556731883/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def terms : SignedPoly := [((-10137/20000),[]), (1,[(9,0,3)]), (1,[(0,6,7)]), (1,[(3,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C0

namespace C1
def rel : Relation := Relation.fan (0,3,9) 7
def clause : Clause := [[(1,[39]), (-1,[37]), (-1,[379]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,1,9⟩
def clause : Clause := [[(-1,[23, 19]), (-1,[12, 39]), (1,[29, 13])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,2,3,8,9⟩
def clause : Clause := [[(-1,[23, 89]), (1,[28, 39]), (-1,[29, 38])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,2,1,8,9⟩
def clause : Clause := [[(-1,[12, 89]), (-1,[28, 19]), (1,[29, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,3,5,6,9⟩
def clause : Clause := [[(-1,[35, 69]), (1,[36, 59]), (-1,[39, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,0,3,1,9⟩
def clause : Clause := [[(-1,[23, 129]), (-1,[12, 239]), (1,[29, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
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
def rel : Relation := Relation.plucker ⟨3,0,5,1,8⟩
def clause : Clause := [[(1,[35, 138]), (-1,[13, 358]), (-1,[38, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨3,4,1,7,9⟩
def clause : Clause := [[(-1,[134, 379]), (1,[347, 139]), (-1,[349, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨7,0,3,1,9⟩
def clause : Clause := [[(1,[37, 179]), (-1,[17, 379]), (-1,[79, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨8,0,4,5,9⟩
def clause : Clause := [[(-1,[48, 589]), (1,[58, 489]), (-1,[89, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨9,0,3,4,5⟩
def clause : Clause := [[(-1,[39, 459]), (1,[49, 359]), (-1,[59, 349])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.six 0 2 1 7 8 9
def clause : Clause := [[(-1,[178, 29]), (-1,[789, 12]), (1,[189, 27]), (-1,[179, 28])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 3 1 7 8 9
def clause : Clause := [[(-1,[178, 39]), (-1,[789, 13]), (1,[189, 37]), (-1,[179, 38])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 4 2 5 7 9
def clause : Clause := [[(-1,[257, 49]), (1,[579, 24]), (-1,[279, 45]), (-1,[259, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 7 3 4 5 1
def clause : Clause := [[(-1,[345, 17]), (-1,[145, 37]), (-1,[135, 47]), (1,[134, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 9 2 3 1 6
def clause : Clause := [[(-1,[123, 69]), (1,[136, 29]), (-1,[126, 39]), (-1,[236, 19])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 0 9 2 4 1 6
def clause : Clause := [[(-1,[124, 69]), (1,[146, 29]), (-1,[126, 49]), (-1,[246, 19])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 0 9 2 5 1 6
def clause : Clause := [[(-1,[125, 69]), (1,[156, 29]), (-1,[126, 59]), (-1,[256, 19])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 0 9 3 1 7 8
def clause : Clause := [[(1,[137, 89]), (-1,[178, 39]), (-1,[378, 19]), (-1,[138, 79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 2 5 0 4 1 7
def clause : Clause := [[(-1,[14, 257]), (1,[147, 25]), (-1,[17, 245]), (-1,[47, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 2 6 0 3 1 9
def clause : Clause := [[(1,[13, 269]), (-1,[139, 26]), (-1,[19, 236]), (-1,[39, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 1 0 5 6 9
def clause : Clause := [[(-1,[56, 139]), (1,[569, 13]), (-1,[69, 135]), (-1,[59, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 1 0 6 7 9
def clause : Clause := [[(-1,[67, 139]), (1,[679, 13]), (-1,[79, 136]), (-1,[69, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 3 9 0 1 7 8
def clause : Clause := [[(-1,[17, 389]), (-1,[178, 39]), (1,[78, 139]), (-1,[18, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 1 6 0 2 3 9
def clause : Clause := [[(-1,[23, 169]), (-1,[239, 16]), (-1,[39, 126]), (1,[29, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 1 6 0 2 8 9
def clause : Clause := [[(-1,[28, 169]), (-1,[289, 16]), (-1,[89, 126]), (1,[29, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 1 7 0 3 8 9
def clause : Clause := [[(-1,[38, 179]), (-1,[389, 17]), (1,[89, 137]), (-1,[39, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 1 8 0 3 7 9
def clause : Clause := [[(1,[37, 189]), (-1,[379, 18]), (-1,[79, 138]), (-1,[39, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 7 8 0 2 3 9
def clause : Clause := [[(-1,[23, 789]), (-1,[239, 78]), (1,[39, 278]), (-1,[29, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,2,6,9)
def clause : Clause := [[(-1,[26]), (-1,[69]), (1,[29]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,3,4,7)
def clause : Clause := [[(1,[34]), (-1,[47]), (-1,[37]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,3,7,9)
def clause : Clause := [[(-1,[37]), (-1,[79]), (1,[39]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,5,1,6)
def clause : Clause := [[(1,[15]), (-1,[16]), (-1,[56]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,5,6,9)
def clause : Clause := [[(-1,[56]), (-1,[69]), (1,[59]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (1,[79]), (-1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (2,7,8,9)
def clause : Clause := [[(-1,[278]), (1,[289]), (-1,[279]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.supportPent (0,2,3,7,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C48

namespace C49
def rel : Relation := Relation.supportPent (1,7,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C49

namespace C50
def rel : Relation := Relation.supportPent (7,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C50

namespace C51
def rel : Relation := Relation.supportPent (0,3,8,7,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C51

namespace C52
def rel : Relation := Relation.supportPent (9,5,4,7,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C52

namespace C53
def rel : Relation := Relation.supportPent (3,6,1,7,8) false
def clause : Clause := [(rel.index facts true).getD []]
end C53

namespace C54
def terms : SignedPoly := [((249/1000),[]), (-1,[(0,2,3)])]
def clause : Clause := [(terms.index facts).getD []]
end C54

namespace C55
def terms : SignedPoly := [((249/1000),[]), (-1,[(5,9,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C55

namespace C56
def terms : SignedPoly := [((249/1000),[]), (-1,[(9,1,0)])]
def clause : Clause := [(terms.index facts).getD []]
end C56

namespace C57
def terms : SignedPoly := [((-10137/20000),[]), (1,[(9,0,8)]), (1,[(0,6,7)]), (1,[(8,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C57

namespace C58
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (0,2,9) 6
def clause : Clause := [[(1,[29]), (-1,[26]), (-1,[269]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (0,3,4) 7
def clause : Clause := [[(1,[34]), (-1,[37]), (-1,[347]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (0,4,1) 6
def clause : Clause := [[(1,[14]), (-1,[46]), (-1,[146]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (0,5,9) 6
def clause : Clause := [[(1,[59]), (-1,[56]), (-1,[569]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (0,7,9) 6
def clause : Clause := [[(1,[79]), (-1,[67]), (-1,[679]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (2,3,9) 7
def clause : Clause := [[(1,[239]), (-1,[237]), (-1,[379]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (2,5,6) 7
def clause : Clause := [[(1,[256]), (-1,[257]), (-1,[567]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (3,4,6) 7
def clause : Clause := [[(1,[346]), (-1,[347]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨0,2,5,6,9⟩
def clause : Clause := [[(-1,[25, 69]), (1,[26, 59]), (-1,[29, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨0,3,6,7,9⟩
def clause : Clause := [[(1,[36, 79]), (-1,[37, 69]), (-1,[39, 67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨0,6,7,8,9⟩
def clause : Clause := [[(-1,[67, 89]), (1,[68, 79]), (-1,[69, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨3,0,2,1,9⟩
def clause : Clause := [[(-1,[23, 139]), (-1,[13, 239]), (1,[39, 123])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨3,0,1,7,8⟩
def clause : Clause := [[(-1,[13, 378]), (1,[37, 138]), (-1,[38, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨3,2,4,6,8⟩
def clause : Clause := [[(1,[234, 368]), (-1,[236, 348]), (-1,[238, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨9,0,2,3,8⟩
def clause : Clause := [[(-1,[29, 389]), (1,[39, 289]), (-1,[89, 239])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 0 3 2 4 5 7
def clause : Clause := [[(-1,[245, 37]), (-1,[457, 23]), (-1,[257, 34]), (1,[247, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 3 1 0 4 5 7
def clause : Clause := [[(-1,[45, 137]), (-1,[457, 13]), (1,[57, 134]), (-1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 1 7 0 2 3 9
def clause : Clause := [[(-1,[23, 179]), (-1,[239, 17]), (1,[39, 127]), (-1,[29, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.affine (0,2,3,9)
def clause : Clause := [[(1,[23]), (1,[39]), (-1,[29]), (-1,[239])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.affine (0,2,1,6)
def clause : Clause := [[(1,[12]), (-1,[16]), (-1,[26]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.affine (3,1,6,9)
def clause : Clause := [[(-1,[136]), (1,[369]), (-1,[139]), (1,[169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.affine (1,6,8,9)
def clause : Clause := [[(-1,[168]), (-1,[189]), (1,[169]), (1,[689])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.fan (2,8,9) 7
def clause : Clause := [[(1,[289]), (-1,[278]), (-1,[789]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨0,2,6,7,9⟩
def clause : Clause := [[(1,[26, 79]), (-1,[27, 69]), (-1,[29, 67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨3,0,6,7,9⟩
def clause : Clause := [[(-1,[36, 379]), (1,[37, 369]), (-1,[39, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨6,0,3,7,9⟩
def clause : Clause := [[(1,[36, 679]), (-1,[67, 369]), (-1,[69, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨7,0,3,1,8⟩
def clause : Clause := [[(-1,[37, 178]), (-1,[17, 378]), (1,[78, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨7,0,3,8,9⟩
def clause : Clause := [[(1,[37, 789]), (-1,[78, 379]), (-1,[79, 378])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.plucker ⟨7,0,1,8,9⟩
def clause : Clause := [[(-1,[17, 789]), (1,[78, 179]), (-1,[79, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.six 0 6 3 1 7 8
def clause : Clause := [[(1,[137, 68]), (-1,[178, 36]), (-1,[378, 16]), (-1,[138, 67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.six 3 7 0 1 6 9
def clause : Clause := [[(-1,[16, 379]), (1,[169, 37]), (-1,[69, 137]), (-1,[19, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(1,[35, 147]), (-1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(-1,[136]), (1,[367]), (-1,[137]), (1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause]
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
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,2,3,7,1) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,7,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (7,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,3,8,7,1) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,5,4,7,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,6,1,7,8) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C54.terms (by
      have hO := p.occupied_ear 7 0 (by decide) (triangleTests_sound (a := 1) (b := 0) (c := 2) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 7) (j := 0) (by decide) hO
      change sarea (W 0) (W 2) (W 3) < 249/1000 at hcap
      norm_num [C54.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C55.terms (by
      have hO := p.occupied_ear 7 0 (by decide) (triangleTests_sound (a := 1) (b := 0) (c := 2) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 7) (j := 5) (by decide) hO
      change sarea (W 5) (W 9) (W 1) < 249/1000 at hcap
      norm_num [C55.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C56.terms (by
      have hO := p.occupied_ear 7 0 (by decide) (triangleTests_sound (a := 1) (b := 0) (c := 2) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 7) (j := 6) (by decide) hO
      change sarea (W 9) (W 1) (W 0) < 249/1000 at hcap
      norm_num [C56.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C57.terms (by
      have hS := p.triangle_spread (i := 6) (j := 0) (k := 3) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 9) (b := 0) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 0) (c := 8) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 8)| ≤ sarea (W 9) (W 0) (W 8) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C57.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 8) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [15, 64], ⟨367, false, (57353/250000)⟩⟩, ⟨.polynomial 1, [16, 63, 35], ⟨37, false, (228631/500000)⟩⟩, ⟨.polynomial 2, [83, 67, 82, 78, 19], ⟨29, true, (153241/500000)⟩⟩, ⟨.polynomial 2, [84, 68, 83, 79, 23], ⟨13, true, (357683/1000000)⟩⟩, ⟨.polynomial 3, [85, 65, 1, 81, 19], ⟨28, true, (56101/500000)⟩⟩, ⟨.polynomial 4, [85, 66, 0, 70, 25], ⟨18, true, (360841/1000000)⟩⟩, ⟨.polynomial 5, [84, 69, 82, 75, 17], ⟨36, true, (172429/1000000)⟩⟩, ⟨.polynomial 6, [88, 53, 87, 63, 27], ⟨123, true, (7647/50000)⟩⟩]
def state0 : List Endpoint := [⟨123, true, (7647/50000)⟩, ⟨36, true, (172429/1000000)⟩, ⟨18, true, (360841/1000000)⟩, ⟨28, true, (56101/500000)⟩, ⟨13, true, (357683/1000000)⟩, ⟨29, true, (153241/500000)⟩, ⟨37, false, (228631/500000)⟩, ⟨367, false, (57353/250000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [89, 46, 86, 65, 24], ⟨235, true, (58211/500000)⟩⟩, ⟨.polynomial 8, [90, 42, 85, 66, 17], ⟨38, true, (243/2500)⟩⟩, ⟨.polynomial 9, [0, 50, 86, 51, 29], ⟨389, true, (27079/250000)⟩⟩, ⟨.polynomial 10, [7, 49, 1, 50, 29], ⟨138, true, (9669/100000)⟩⟩, ⟨.polynomial 11, [54, 46, 52, 49, 15], ⟨347, true, (4969/50000)⟩⟩, ⟨.polynomial 12, [79, 47, 75, 50, 11], ⟨179, true, (7093/62500)⟩⟩, ⟨.polynomial 13, [85, 41, 75, 45, 26], ⟨489, true, (103239/1000000)⟩⟩, ⟨.polynomial 14, [91, 45, 83, 55, 29], ⟨359, true, (81123/500000)⟩⟩]
def state1 : List Endpoint := [⟨359, true, (81123/500000)⟩, ⟨489, true, (103239/1000000)⟩, ⟨179, true, (7093/62500)⟩, ⟨347, true, (4969/50000)⟩, ⟨138, true, (9669/100000)⟩, ⟨389, true, (27079/250000)⟩, ⟨38, true, (243/2500)⟩, ⟨235, true, (58211/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [78, 5, 77, 50, 31], ⟨789, true, (3571/31250)⟩⟩, ⟨.polynomial 16, [85, 2, 78, 47, 31], ⟨589, true, (111357/1000000)⟩⟩, ⟨.polynomial 17, [43, 15, 1, 98, 4, 13, 18], ⟨27, true, (111979/1000000)⟩⟩, ⟨.polynomial 18, [44, 95, 2, 15, 5, 9, 19], ⟨37, true, (35667/200000)⟩⟩, ⟨.polynomial 19, [69, 90, 65, 95, 68, 92, 44], ⟨579, true, (98699/1000000)⟩⟩, ⟨.polynomial 20, [64, 87, 53, 1, 60, 93, 26], ⟨57, true, (120643/1000000)⟩⟩, ⟨.polynomial 21, [14, 85, 69, 98, 81, 87, 42], ⟨136, true, (6183/40000)⟩⟩, ⟨.polynomial 22, [77, 86, 70, 93, 76, 88, 43], ⟨146, true, (8611/50000)⟩⟩]
def state2 : List Endpoint := [⟨146, true, (8611/50000)⟩, ⟨136, true, (6183/40000)⟩, ⟨57, true, (120643/1000000)⟩, ⟨579, true, (98699/1000000)⟩, ⟨37, true, (35667/200000)⟩, ⟨27, true, (111979/1000000)⟩, ⟨589, true, (111357/1000000)⟩, ⟨789, true, (3571/31250)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [75, 87, 71, 92, 74, 89, 44], ⟨156, true, (29967/200000)⟩⟩, ⟨.polynomial 24, [50, 101, 60, 90, 13, 87, 34], ⟨137, true, (57141/500000)⟩⟩, ⟨.polynomial 25, [100, 75, 92, 81, 98, 77, 49], ⟨147, true, (30033/200000)⟩⟩, ⟨.polynomial 26, [63, 106, 92, 86, 103, 74, 44], ⟨269, true, (150211/1000000)⟩⟩, ⟨.polynomial 27, [97, 64, 91, 67, 96, 5, 45], ⟨569, true, (35859/200000)⟩⟩, ⟨.polynomial 28, [93, 65, 91, 6, 92, 3, 46], ⟨679, true, (120761/1000000)⟩⟩, ⟨.polynomial 29, [96, 19, 55, 106, 24, 64, 33], ⟨78, true, (194337/1000000)⟩⟩, ⟨.polynomial 30, [112, 57, 87, 98, 107, 78, 51], ⟨136, true, (87653/500000)⟩⟩]
def state3 : List Endpoint := [⟨136, true, (87653/500000)⟩, ⟨78, true, (194337/1000000)⟩, ⟨679, true, (120761/1000000)⟩, ⟨569, true, (35859/200000)⟩, ⟨269, true, (150211/1000000)⟩, ⟨147, true, (30033/200000)⟩, ⟨137, true, (57141/500000)⟩, ⟨156, true, (29967/200000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [27, 58, 76, 99, 93, 79, 52], ⟨168, true, (178463/1000000)⟩⟩, ⟨.polynomial 32, [23, 19, 22, 99, 109, 58, 42], ⟨137, true, (1207/10000)⟩⟩, ⟨.polynomial 33, [68, 28, 96, 22, 110, 59, 34], ⟨37, true, (191553/1000000)⟩⟩, ⟨.polynomial 34, [116, 18, 91, 4, 32, 70, 50], ⟨278, true, (11257/100000)⟩⟩, ⟨.polynomial 35, [17, 14, 85], ⟨25, true, (162811/500000)⟩⟩, ⟨.polynomial 36, [116, 100, 9], ⟨29, true, (336211/1000000)⟩⟩, ⟨.polynomial 37, [3, 110, 25], ⟨34, true, (383933/1000000)⟩⟩, ⟨.polynomial 38, [32, 106, 7], ⟨13, true, (88147/200000)⟩⟩]
def state4 : List Endpoint := [⟨13, true, (88147/200000)⟩, ⟨34, true, (383933/1000000)⟩, ⟨29, true, (336211/1000000)⟩, ⟨25, true, (162811/500000)⟩, ⟨278, true, (11257/100000)⟩, ⟨37, true, (191553/1000000)⟩, ⟨137, true, (1207/10000)⟩, ⟨168, true, (178463/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨13, true, (88147/200000)⟩, ⟨34, true, (383933/1000000)⟩, ⟨29, true, (336211/1000000)⟩, ⟨25, true, (162811/500000)⟩, ⟨278, true, (11257/100000)⟩, ⟨37, true, (191553/1000000)⟩, ⟨137, true, (1207/10000)⟩, ⟨168, true, (178463/1000000)⟩, ⟨136, true, (87653/500000)⟩, ⟨78, true, (194337/1000000)⟩, ⟨679, true, (120761/1000000)⟩, ⟨569, true, (35859/200000)⟩, ⟨269, true, (150211/1000000)⟩, ⟨147, true, (30033/200000)⟩, ⟨156, true, (29967/200000)⟩, ⟨146, true, (8611/50000)⟩, ⟨57, true, (120643/1000000)⟩, ⟨579, true, (98699/1000000)⟩, ⟨589, true, (111357/1000000)⟩, ⟨789, true, (3571/31250)⟩, ⟨359, true, (81123/500000)⟩, ⟨179, true, (7093/62500)⟩, ⟨389, true, (27079/250000)⟩, ⟨38, true, (243/2500)⟩, ⟨235, true, (58211/500000)⟩, ⟨36, true, (172429/1000000)⟩, ⟨28, true, (56101/500000)⟩, ⟨367, false, (57353/250000)⟩, ⟨189, false, (6555732781369/10040000000000)⟩, ⟨158, false, (2071288247/2520040000)⟩, ⟨378, false, (193112761053/500000000000)⟩, ⟨139, false, (6629373901369/10040000000000)⟩, ⟨359, false, (189/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨17, false, (128252943/251000000)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (26405392173/31500500000)⟩, ⟨39, false, (52244304203/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010428613/31500500000)⟩, ⟨29, false, (141943953/251000000)⟩, ⟨27, false, (2325597803561/5500000000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (32144831328029/125500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (279/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (26908104513/55000000000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (5490071387/31500500000)⟩, ⟨39, true, (347/500)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 18, 19, 22, 23, 24, 26, 29, 30, 31, 33, 35, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 68, 69, 70, 72, 74, 78, 79, 80, 81, 83, 85, 87, 89, 90, 92, 94, 95, 96, 97, 98, 100, 101, 103, 104, 105, 106, 107, 109, 112, 113, 115, 116, 118, 119, 120, 121] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [5, 43, 58], ⟨79, false, (544709/1000000)⟩⟩, ⟨.polynomial 40, [84, 81, 16], ⟨14, true, (17911/50000)⟩⟩, ⟨.polynomial 41, [83, 82, 16], ⟨15, true, (67167/200000)⟩⟩, ⟨.polynomial 42, [84, 79, 14], ⟨59, true, (73059/200000)⟩⟩, ⟨.polynomial 43, [20, 13, 58], ⟨58, true, (20399/50000)⟩⟩, ⟨.polynomial 44, [82, 81, 15], ⟨79, true, (306761/1000000)⟩⟩, ⟨.polynomial 45, [72, 70, 23], ⟨259, true, (284699/1000000)⟩⟩, ⟨.polynomial 46, [11, 71, 26], ⟨289, true, (159921/500000)⟩⟩]
def state5 : List Endpoint := [⟨289, true, (159921/500000)⟩, ⟨259, true, (284699/1000000)⟩, ⟨79, true, (306761/1000000)⟩, ⟨58, true, (20399/50000)⟩, ⟨59, true, (73059/200000)⟩, ⟨15, true, (67167/200000)⟩, ⟨14, true, (17911/50000)⟩, ⟨79, false, (544709/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 47, [14, 66, 29], ⟨139, true, (81797/250000)⟩⟩, ⟨.polynomial 48, [97, 47], ⟨27, true, (27929/200000)⟩⟩, ⟨.polynomial 49, [89, 59], ⟨127, true, (80399/500000)⟩⟩, ⟨.polynomial 50, [20, 59], ⟨278, true, (114011/1000000)⟩⟩, ⟨.polynomial 51, [12, 50], ⟨37, true, (55149/250000)⟩⟩, ⟨.polynomial 52, [9, 12], ⟨579, true, (170789/1000000)⟩⟩, ⟨.polynomial 53, [41, 44], ⟨368, false, (368559/1000000)⟩⟩, ⟨.polynomial 54, [], ⟨23, false, (249/1000)⟩⟩]
def state6 : List Endpoint := [⟨23, false, (249/1000)⟩, ⟨368, false, (368559/1000000)⟩, ⟨579, true, (170789/1000000)⟩, ⟨37, true, (55149/250000)⟩, ⟨278, true, (114011/1000000)⟩, ⟨127, true, (80399/500000)⟩, ⟨27, true, (27929/200000)⟩, ⟨139, true, (81797/250000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 55, [], ⟨159, false, (249/1000)⟩⟩, ⟨.polynomial 56, [], ⟨19, false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 3,8, false⟩, [69, 86, 100, 8, 41, 90, 80], ⟨378, true, (46783/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [69, 85, 35, 9, 20, 93, 82], ⟨347, true, (69193/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [69, 85, 100, 107, 106, 44, 80], ⟨356, true, (293771/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [70, 86, 101, 108, 8, 94, 27], ⟨367, true, (126323/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [71, 87, 102, 109, 107, 93, 13], ⟨369, true, (37839/100000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,5, false⟩, [72, 88, 103, 110, 107, 93, 80], ⟨456, true, (17797/125000)⟩⟩]
def state7 : List Endpoint := [⟨456, true, (17797/125000)⟩, ⟨369, true, (37839/100000)⟩, ⟨367, true, (126323/1000000)⟩, ⟨356, true, (293771/1000000)⟩, ⟨347, true, (69193/500000)⟩, ⟨378, true, (46783/500000)⟩, ⟨19, false, (249/1000)⟩, ⟨159, false, (249/1000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 4,1, false⟩, [73, 89, 104, 111, 22, 93], ⟨146, true, (90923/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,9, false⟩, [74, 90, 105, 112, 21, 18, 80], ⟨569, true, (192563/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [75, 91, 106, 113, 20, 90, 47], ⟨679, true, (4477/31250)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,1, false⟩, [73, 7, 109, 14, 24, 87, 84], ⟨157, true, (204837/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,6, false⟩, [74, 8, 110, 15, 109, 7, 4], ⟨567, true, (128803/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,1, false⟩, [73, 37, 109, 54, 26, 89], ⟨156, true, (512/3125)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [74, 38, 110, 55, 39, 11, 82], ⟨678, true, (29999/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,3, true⟩, [74, 89, 25, 18, 74], ⟨37, false, (429501/1000000)⟩⟩]
def state8 : List Endpoint := [⟨37, false, (429501/1000000)⟩, ⟨678, true, (29999/250000)⟩, ⟨156, true, (512/3125)⟩, ⟨567, true, (128803/1000000)⟩, ⟨157, true, (204837/1000000)⟩, ⟨679, true, (4477/31250)⟩, ⟨569, true, (192563/1000000)⟩, ⟨146, true, (90923/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,3,9), 7, 0,1, false⟩, [75, 90, 26, 19, 76, 14], ⟨17, false, (119161/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,9, false⟩, [76, 91, 27, 20, 76], ⟨79, false, (257833/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 3,5, false⟩, [77, 92, 28, 21, 120, 54], ⟨357, true, (102561/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [78, 93, 29, 22, 119, 98, 91], ⟨457, true, (567/5000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [79, 94, 30, 23, 31, 95, 54], ⟨578, true, (133207/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 8,9, false⟩, [80, 95, 31, 24, 112, 59], ⟨789, true, (117899/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [79, 8, 118, 119, 120, 2, 51], ⟨467, true, (103929/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 1,9, false⟩, [80, 9, 119, 120, 21, 22], ⟨169, false, (106957/500000)⟩⟩]
def state9 : List Endpoint := [⟨169, false, (106957/500000)⟩, ⟨467, true, (103929/1000000)⟩, ⟨789, true, (117899/1000000)⟩, ⟨578, true, (133207/1000000)⟩, ⟨457, true, (567/5000)⟩, ⟨357, true, (102561/1000000)⟩, ⟨79, false, (257833/500000)⟩, ⟨17, false, (119161/250000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨169, false, (106957/500000)⟩, ⟨467, true, (103929/1000000)⟩, ⟨789, true, (117899/1000000)⟩, ⟨578, true, (133207/1000000)⟩, ⟨457, true, (567/5000)⟩, ⟨357, true, (102561/1000000)⟩, ⟨79, false, (257833/500000)⟩, ⟨17, false, (119161/250000)⟩, ⟨37, false, (429501/1000000)⟩, ⟨678, true, (29999/250000)⟩, ⟨567, true, (128803/1000000)⟩, ⟨157, true, (204837/1000000)⟩, ⟨679, true, (4477/31250)⟩, ⟨569, true, (192563/1000000)⟩, ⟨146, true, (90923/500000)⟩, ⟨369, true, (37839/100000)⟩, ⟨367, true, (126323/1000000)⟩, ⟨347, true, (69193/500000)⟩, ⟨378, true, (46783/500000)⟩, ⟨19, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨368, false, (368559/1000000)⟩, ⟨579, true, (170789/1000000)⟩, ⟨278, true, (114011/1000000)⟩, ⟨127, true, (80399/500000)⟩, ⟨139, true, (81797/250000)⟩, ⟨289, true, (159921/500000)⟩, ⟨79, true, (306761/1000000)⟩, ⟨13, true, (88147/200000)⟩, ⟨29, true, (336211/1000000)⟩, ⟨25, true, (162811/500000)⟩, ⟨137, true, (1207/10000)⟩, ⟨168, true, (178463/1000000)⟩, ⟨136, true, (87653/500000)⟩, ⟨78, true, (194337/1000000)⟩, ⟨269, true, (150211/1000000)⟩, ⟨57, true, (120643/1000000)⟩, ⟨589, true, (111357/1000000)⟩, ⟨389, true, (27079/250000)⟩, ⟨38, true, (243/2500)⟩, ⟨235, true, (58211/500000)⟩, ⟨28, true, (56101/500000)⟩, ⟨189, false, (6555732781369/10040000000000)⟩, ⟨158, false, (2071288247/2520040000)⟩, ⟨139, false, (6629373901369/10040000000000)⟩, ⟨359, false, (189/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (26405392173/31500500000)⟩, ⟨39, false, (52244304203/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010428613/31500500000)⟩, ⟨29, false, (141943953/251000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (32144831328029/125500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (279/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (5490071387/31500500000)⟩, ⟨39, true, (347/500)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 17, 18, 20, 21, 22, 24, 25, 26, 28, 29, 31, 32, 34, 40, 42, 43, 46, 47, 48, 49, 52, 56, 58, 62, 63, 64, 66, 68, 69, 71, 72, 73, 74, 75, 76, 77, 79, 80, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 110, 111, 112, 115, 116, 117, 118, 120, 121, 122, 123, 124, 125, 128, 129] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [52, 3, 34, 36, 90, 40, 78], ⟨237, true, (98193/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,2, false⟩, [52, 14, 81, 85, 31, 30], ⟨26, true, (93259/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 3,5, true⟩, [53, 15, 82, 86, 58, 47], ⟨356, false, (735583/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 8,9, true⟩, [54, 16, 83, 87, 53, 40], ⟨689, false, (613787/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 0,8, false⟩, [10, 16, 84, 85, 38, 83], ⟨68, true, (16021/100000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 2,3, false⟩, [11, 17, 85, 86, 95, 4, 82], ⟨236, true, (127481/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 2,8, false⟩, [12, 18, 86, 87, 47, 29, 32], ⟨268, true, (5999/40000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 3,8, false⟩, [13, 19, 87, 88, 46, 25, 45], ⟨368, true, (19447/200000)⟩⟩]
def state10 : List Endpoint := [⟨368, true, (19447/200000)⟩, ⟨268, true, (5999/40000)⟩, ⟨236, true, (127481/1000000)⟩, ⟨68, true, (16021/100000)⟩, ⟨689, false, (613787/1000000)⟩, ⟨356, false, (735583/1000000)⟩, ⟨26, true, (93259/1000000)⟩, ⟨237, true, (98193/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [58, 10, 35, 42, 98, 86, 85], ⟨237, true, (839/6250)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 1,6, false⟩, [58, 75, 81, 0, 82, 42, 72], ⟨167, true, (20633/200000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 3,8, false⟩, [57, 32, 82, 84, 88, 77, 48], ⟨378, true, (94891/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 1,9, true⟩, [8, 21, 27, 16, 36, 75, 74], ⟨179, true, (134007/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,6, true⟩, [55, 74, 15, 23, 87, 85, 5], ⟨267, true, (32061/250000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,2, false⟩, [55, 15, 1, 75, 102, 54, 42], ⟨27, true, (10889/62500)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [56, 16, 2, 76, 42, 53, 102], ⟨37, true, (244229/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 3,6, true⟩, [57, 17, 3, 77, 48, 7, 30], ⟨367, true, (1211/8000)⟩⟩]
def state11 : List Endpoint := [⟨367, true, (1211/8000)⟩, ⟨37, true, (244229/1000000)⟩, ⟨27, true, (10889/62500)⟩, ⟨267, true, (32061/250000)⟩, ⟨179, true, (134007/1000000)⟩, ⟨378, true, (94891/1000000)⟩, ⟨167, true, (20633/200000)⟩, ⟨237, true, (839/6250)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨367, true, (1211/8000)⟩, ⟨37, true, (244229/1000000)⟩, ⟨27, true, (10889/62500)⟩, ⟨267, true, (32061/250000)⟩, ⟨179, true, (134007/1000000)⟩, ⟨378, true, (94891/1000000)⟩, ⟨167, true, (20633/200000)⟩, ⟨236, true, (127481/1000000)⟩, ⟨68, true, (16021/100000)⟩, ⟨689, false, (613787/1000000)⟩, ⟨26, true, (93259/1000000)⟩, ⟨169, false, (106957/500000)⟩, ⟨467, true, (103929/1000000)⟩, ⟨789, true, (117899/1000000)⟩, ⟨457, true, (567/5000)⟩, ⟨17, false, (119161/250000)⟩, ⟨37, false, (429501/1000000)⟩, ⟨678, true, (29999/250000)⟩, ⟨567, true, (128803/1000000)⟩, ⟨157, true, (204837/1000000)⟩, ⟨679, true, (4477/31250)⟩, ⟨569, true, (192563/1000000)⟩, ⟨146, true, (90923/500000)⟩, ⟨347, true, (69193/500000)⟩, ⟨19, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨368, false, (368559/1000000)⟩, ⟨127, true, (80399/500000)⟩, ⟨13, true, (88147/200000)⟩, ⟨137, true, (1207/10000)⟩, ⟨168, true, (178463/1000000)⟩, ⟨78, true, (194337/1000000)⟩, ⟨269, true, (150211/1000000)⟩, ⟨57, true, (120643/1000000)⟩, ⟨389, true, (27079/250000)⟩, ⟨38, true, (243/2500)⟩, ⟨139, false, (6629373901369/10040000000000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨49, false, (26405392173/31500500000)⟩, ⟨39, false, (52244304203/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010428613/31500500000)⟩, ⟨29, false, (141943953/251000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (32144831328029/125500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (5490071387/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 5, 6, 10, 11, 12, 14, 16, 17, 18, 20, 23, 24, 25, 26, 27, 28, 29, 30, 33, 35, 36, 37, 40, 44, 47, 48, 50, 51, 52, 54, 55, 60, 62, 63, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 106] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(6,8,9), 7, 2,3, false⟩, [9, 13, 20, 17, 7, 65, 64], ⟨237, true, (67993/500000)⟩⟩, ⟨.polynomial 0, [68, 1], ⟨39, true, (30049/40000)⟩⟩, ⟨.polynomial 57, [69, 19], ⟨89, true, (359923/500000)⟩⟩, ⟨.polynomial 58, [5, 36, 65], ⟨25, true, (387867/1000000)⟩⟩, ⟨.polynomial 59, [14, 70, 36], ⟨29, true, (33647/100000)⟩⟩, ⟨.polynomial 60, [6, 76, 28], ⟨34, true, (95123/200000)⟩⟩, ⟨.polynomial 1, [50, 7, 61], ⟨79, false, (492033/1000000)⟩⟩, ⟨.polynomial 61, [79, 76, 29], ⟨14, true, (183923/500000)⟩⟩]
def state12 : List Endpoint := [⟨14, true, (183923/500000)⟩, ⟨79, false, (492033/1000000)⟩, ⟨34, true, (95123/200000)⟩, ⟨29, true, (33647/100000)⟩, ⟨25, true, (387867/1000000)⟩, ⟨89, true, (359923/500000)⟩, ⟨39, true, (30049/40000)⟩, ⟨237, true, (67993/500000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 62, [78, 74, 29], ⟨59, true, (378563/1000000)⟩⟩, ⟨.polynomial 63, [78, 76, 15], ⟨17, true, (57833/200000)⟩⟩, ⟨.polynomial 64, [79, 18, 40], ⟨18, true, (431673/1000000)⟩⟩, ⟨.polynomial 65, [78, 77, 31], ⟨79, true, (20579/62500)⟩⟩, ⟨.polynomial 66, [11, 72, 67], ⟨239, true, (160993/500000)⟩⟩, ⟨.polynomial 67, [75, 40, 32], ⟨125, true, (91727/200000)⟩⟩, ⟨.polynomial 68, [76, 17, 32], ⟨256, true, (350047/1000000)⟩⟩, ⟨.polynomial 69, [38, 15, 27], ⟨346, true, (39369/100000)⟩⟩]
def state13 : List Endpoint := [⟨346, true, (39369/100000)⟩, ⟨256, true, (350047/1000000)⟩, ⟨125, true, (91727/200000)⟩, ⟨239, true, (160993/500000)⟩, ⟨79, true, (20579/62500)⟩, ⟨18, true, (431673/1000000)⟩, ⟨17, true, (57833/200000)⟩, ⟨59, true, (378563/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 70, [45, 71, 20], ⟨139, true, (347707/1000000)⟩⟩, ⟨.polynomial 3, [91, 14, 12, 52, 61], ⟨28, true, (120167/1000000)⟩⟩, ⟨.polynomial 71, [14, 84, 13, 88, 60], ⟨26, true, (102067/1000000)⟩⟩, ⟨.polynomial 72, [20, 85, 17, 86, 12], ⟨36, true, (23519/125000)⟩⟩, ⟨.polynomial 73, [87, 17, 86, 51, 13], ⟨68, true, (172791/1000000)⟩⟩, ⟨.polynomial 74, [95, 4, 49, 8, 65], ⟨123, true, (210123/1000000)⟩⟩, ⟨.polynomial 8, [96, 56, 20, 87, 62], ⟨38, true, (1327/12500)⟩⟩, ⟨.polynomial 9, [0, 80, 21, 81, 70], ⟨389, true, (5877/50000)⟩⟩]
def state14 : List Endpoint := [⟨389, true, (5877/50000)⟩, ⟨38, true, (1327/12500)⟩, ⟨123, true, (210123/1000000)⟩, ⟨68, true, (172791/1000000)⟩, ⟨36, true, (23519/125000)⟩, ⟨26, true, (102067/1000000)⟩, ⟨28, true, (120167/1000000)⟩, ⟨139, true, (347707/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 75, [52, 29, 1, 53, 40], ⟨138, true, (63603/500000)⟩⟩, ⟨.polynomial 76, [32, 83, 90, 9, 51], ⟨234, true, (131509/1000000)⟩⟩, ⟨.polynomial 12, [16, 81, 14, 55, 42], ⟨179, true, (19393/125000)⟩⟩, ⟨.polynomial 77, [22, 3, 24, 14, 71], ⟨289, true, (327193/1000000)⟩⟩, ⟨.polynomial 14, [26, 82, 19, 85, 71], ⟨359, true, (199017/1000000)⟩⟩, ⟨.polynomial 15, [17, 5, 26, 84, 73], ⟨789, true, (127399/1000000)⟩⟩, ⟨.polynomial 78, [93, 31, 44, 104, 92, 24, 76], ⟨247, true, (53633/500000)⟩⟩, ⟨.polynomial 21, [9, 97, 92, 29, 38, 99, 79], ⟨136, true, (8953/50000)⟩⟩]
def state15 : List Endpoint := [⟨136, true, (8953/50000)⟩, ⟨247, true, (53633/500000)⟩, ⟨789, true, (127399/1000000)⟩, ⟨359, true, (199017/1000000)⟩, ⟨289, true, (327193/1000000)⟩, ⟨179, true, (19393/125000)⟩, ⟨234, true, (131509/1000000)⟩, ⟨138, true, (63603/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def kept16 : List Endpoint := [⟨136, true, (8953/50000)⟩, ⟨247, true, (53633/500000)⟩, ⟨789, true, (127399/1000000)⟩, ⟨359, true, (199017/1000000)⟩, ⟨289, true, (327193/1000000)⟩, ⟨179, true, (19393/125000)⟩, ⟨234, true, (131509/1000000)⟩, ⟨138, true, (63603/500000)⟩, ⟨389, true, (5877/50000)⟩, ⟨38, true, (1327/12500)⟩, ⟨68, true, (172791/1000000)⟩, ⟨36, true, (23519/125000)⟩, ⟨26, true, (102067/1000000)⟩, ⟨28, true, (120167/1000000)⟩, ⟨139, true, (347707/1000000)⟩, ⟨256, true, (350047/1000000)⟩, ⟨125, true, (91727/200000)⟩, ⟨239, true, (160993/500000)⟩, ⟨79, true, (20579/62500)⟩, ⟨18, true, (431673/1000000)⟩, ⟨17, true, (57833/200000)⟩, ⟨59, true, (378563/1000000)⟩, ⟨14, true, (183923/500000)⟩, ⟨79, false, (492033/1000000)⟩, ⟨34, true, (95123/200000)⟩, ⟨29, true, (33647/100000)⟩, ⟨89, true, (359923/500000)⟩, ⟨39, true, (30049/40000)⟩, ⟨237, true, (67993/500000)⟩, ⟨27, true, (10889/62500)⟩, ⟨378, true, (94891/1000000)⟩, ⟨236, true, (127481/1000000)⟩, ⟨169, false, (106957/500000)⟩, ⟨457, true, (567/5000)⟩, ⟨17, false, (119161/250000)⟩, ⟨19, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨13, true, (88147/200000)⟩, ⟨139, false, (6629373901369/10040000000000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨39, false, (52244304203/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (141943953/251000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (5490071387/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked16 : references state15 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 30, 31, 34, 37, 39, 43, 46, 47, 56, 57, 60, 68, 69, 70, 71, 73, 74, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 105, 106] = some kept16 := by decide +kernel

def steps16 : List Step := [⟨.polynomial 23, [16, 63, 59, 21, 15, 65, 47], ⟨156, true, (39049/200000)⟩⟩, ⟨.polynomial 24, [52, 28, 31, 66, 8, 19, 43], ⟨137, true, (68781/500000)⟩⟩, ⟨.polynomial 25, [24, 62, 22, 63, 70, 18, 51], ⟨147, true, (22341/125000)⟩⟩, ⟨.polynomial 26, [17, 15, 68, 34, 30, 62, 48], ⟨269, true, (22199/125000)⟩⟩, ⟨.polynomial 79, [73, 2, 37, 41, 72, 59, 43], ⟨57, true, (5623/40000)⟩⟩, ⟨.polynomial 27, [72, 19, 68, 60, 26, 5, 50], ⟨569, true, (226339/1000000)⟩⟩, ⟨.polynomial 28, [70, 20, 24, 6, 69, 4, 51], ⟨679, true, (157711/1000000)⟩⟩, ⟨.polynomial 29, [27, 15, 58, 34, 26, 61, 45], ⟨78, true, (1363/6250)⟩⟩]
def state16 : List Endpoint := [⟨78, true, (1363/6250)⟩, ⟨679, true, (157711/1000000)⟩, ⟨569, true, (226339/1000000)⟩, ⟨57, true, (5623/40000)⟩, ⟨269, true, (22199/125000)⟩, ⟨147, true, (22341/125000)⟩, ⟨137, true, (68781/500000)⟩, ⟨156, true, (39049/200000)⟩] ++ kept16
theorem checked16 : replayWithCorners facts clauses kept16 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 30, [78, 60, 25, 74, 35, 67, 55], ⟨136, true, (95893/500000)⟩⟩, ⟨.polynomial 31, [22, 61, 13, 75, 35, 68, 56], ⟨168, true, (191949/1000000)⟩⟩, ⟨.polynomial 80, [80, 15, 27, 30, 35, 8, 54], ⟨127, true, (185491/1000000)⟩⟩, ⟨.polynomial 34, [81, 13, 28, 3, 36, 41, 55], ⟨278, true, (27493/200000)⟩⟩, ⟨.polynomial 81, [48, 37, 56], ⟨239, false, (23181/31250)⟩⟩, ⟨.polynomial 35, [42, 8, 73], ⟨25, true, (407799/1000000)⟩⟩, ⟨.polynomial 82, [26, 80, 73], ⟨12, true, (288067/1000000)⟩⟩, ⟨.polynomial 36, [27, 78, 11], ⟨29, true, (372659/1000000)⟩⟩]
def state17 : List Endpoint := [⟨29, true, (372659/1000000)⟩, ⟨12, true, (288067/1000000)⟩, ⟨25, true, (407799/1000000)⟩, ⟨239, false, (23181/31250)⟩, ⟨278, true, (27493/200000)⟩, ⟨127, true, (185491/1000000)⟩, ⟨168, true, (191949/1000000)⟩, ⟨136, true, (95893/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 38, [27, 82, 7], ⟨13, true, (236469/500000)⟩⟩, ⟨.polynomial 83, [28, 61, 80], ⟨369, false, (54811/100000)⟩⟩, ⟨.polynomial 41, [85, 84, 17], ⟨15, true, (76249/200000)⟩⟩, ⟨.polynomial 42, [86, 82, 13], ⟨59, true, (412339/1000000)⟩⟩, ⟨.polynomial 44, [84, 83, 13], ⟨79, true, (343711/1000000)⟩⟩, ⟨.polynomial 84, [31, 84, 63], ⟨689, false, (38169/62500)⟩⟩, ⟨.polynomial 85, [14, 1, 64], ⟨789, false, (19669/62500)⟩⟩, ⟨.polynomial 86, [14, 5, 55], ⟨139, false, (285119/500000)⟩⟩]
def state18 : List Endpoint := [⟨139, false, (285119/500000)⟩, ⟨789, false, (19669/62500)⟩, ⟨689, false, (38169/62500)⟩, ⟨79, true, (343711/1000000)⟩, ⟨59, true, (412339/1000000)⟩, ⟨15, true, (76249/200000)⟩, ⟨369, false, (54811/100000)⟩, ⟨13, true, (236469/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 47, [22, 78, 29], ⟨139, true, (192853/500000)⟩⟩, ⟨.polynomial 87, [15, 57, 3], ⟨189, false, (632669/1000000)⟩⟩, ⟨.polynomial 51, [9, 60], ⟨37, true, (252583/1000000)⟩⟩, ⟨.polynomial 52, [7, 50], ⟨579, true, (3344/15625)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 3,8, false⟩, [78, 29, 96, 57, 37, 90, 84], ⟨378, true, (19009/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [78, 89, 24, 58, 53, 35, 86], ⟨347, true, (86297/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [78, 89, 96, 42, 57, 47, 5], ⟨369, true, (429097/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [79, 90, 97, 43, 10, 89, 36], ⟨679, true, (20179/125000)⟩⟩]
def state19 : List Endpoint := [⟨679, true, (20179/125000)⟩, ⟨369, true, (429097/1000000)⟩, ⟨347, true, (86297/500000)⟩, ⟨378, true, (19009/200000)⟩, ⟨579, true, (3344/15625)⟩, ⟨37, true, (252583/1000000)⟩, ⟨189, false, (632669/1000000)⟩, ⟨139, true, (192853/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨679, true, (20179/125000)⟩, ⟨369, true, (429097/1000000)⟩, ⟨347, true, (86297/500000)⟩, ⟨378, true, (19009/200000)⟩, ⟨579, true, (3344/15625)⟩, ⟨37, true, (252583/1000000)⟩, ⟨189, false, (632669/1000000)⟩, ⟨139, true, (192853/500000)⟩, ⟨139, false, (285119/500000)⟩, ⟨789, false, (19669/62500)⟩, ⟨79, true, (343711/1000000)⟩, ⟨59, true, (412339/1000000)⟩, ⟨15, true, (76249/200000)⟩, ⟨13, true, (236469/500000)⟩, ⟨29, true, (372659/1000000)⟩, ⟨12, true, (288067/1000000)⟩, ⟨25, true, (407799/1000000)⟩, ⟨239, false, (23181/31250)⟩, ⟨278, true, (27493/200000)⟩, ⟨127, true, (185491/1000000)⟩, ⟨136, true, (95893/500000)⟩, ⟨78, true, (1363/6250)⟩, ⟨269, true, (22199/125000)⟩, ⟨147, true, (22341/125000)⟩, ⟨137, true, (68781/500000)⟩, ⟨156, true, (39049/200000)⟩, ⟨247, true, (53633/500000)⟩, ⟨359, true, (199017/1000000)⟩, ⟨138, true, (63603/500000)⟩, ⟨389, true, (5877/50000)⟩, ⟨38, true, (1327/12500)⟩, ⟨36, true, (23519/125000)⟩, ⟨239, true, (160993/500000)⟩, ⟨17, true, (57833/200000)⟩, ⟨89, true, (359923/500000)⟩, ⟨39, true, (30049/40000)⟩, ⟨237, true, (67993/500000)⟩, ⟨169, false, (106957/500000)⟩, ⟨19, false, (249/1000)⟩, ⟨259, false, (189/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨39, false, (52244304203/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (141943953/251000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (5490071387/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked20 : references state19 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 23, 24, 28, 29, 30, 31, 33, 35, 39, 40, 41, 43, 49, 52, 58, 59, 60, 64, 67, 72, 73, 74, 75, 76, 77, 78, 79, 80, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 1,7, true⟩, [44, 20, 63, 31, 33, 24], ⟨167, true, (25853/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [45, 21, 64, 32, 22, 4, 49], ⟨678, true, (25927/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 0,3, true⟩, [45, 3, 62, 33, 45], ⟨36, false, (61433/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 5,9, false⟩, [46, 4, 63, 34, 14, 30], ⟨569, true, (235681/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,3, true⟩, [47, 55, 14, 9, 47], ⟨37, false, (392551/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,1, false⟩, [48, 56, 15, 10, 49, 43], ⟨17, false, (460791/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,8, true⟩, [49, 57, 16, 11, 36, 47], ⟨78, false, (370909/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,9, false⟩, [50, 58, 17, 12, 50], ⟨79, false, (483679/1000000)⟩⟩]
def state20 : List Endpoint := [⟨79, false, (483679/1000000)⟩, ⟨78, false, (370909/1000000)⟩, ⟨17, false, (460791/1000000)⟩, ⟨37, false, (392551/1000000)⟩, ⟨569, true, (235681/1000000)⟩, ⟨36, false, (61433/200000)⟩, ⟨678, true, (25927/200000)⟩, ⟨167, true, (25853/250000)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,3,9), 7, 3,1, false⟩, [51, 59, 18, 13, 21, 16], ⟨137, false, (216897/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [52, 60, 19, 14, 75, 63, 59], ⟨457, true, (2869/25000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 1,9, true⟩, [53, 61, 20, 15, 72, 17], ⟨179, true, (21287/125000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 8,9, false⟩, [54, 62, 21, 16, 45, 40], ⟨789, true, (129447/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,2, false⟩, [54, 8, 72, 76, 28, 26], ⟨26, true, (4399/40000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 3,8, false⟩, [7, 12, 74, 76, 43, 41, 16], ⟨368, true, (10403/100000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 0,3, false⟩, [6, 14, 74, 75, 19, 49], ⟨36, true, (12063/62500)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 2,3, false⟩, [7, 15, 75, 76, 82, 51, 47], ⟨236, true, (145293/1000000)⟩⟩]
def state21 : List Endpoint := [⟨236, true, (145293/1000000)⟩, ⟨36, true, (12063/62500)⟩, ⟨368, true, (10403/100000)⟩, ⟨26, true, (4399/40000)⟩, ⟨789, true, (129447/1000000)⟩, ⟨179, true, (21287/125000)⟩, ⟨457, true, (2869/25000)⟩, ⟨137, false, (216897/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,7,9), 6, 3,7, true⟩, [8, 16, 76, 77, 11, 67], ⟨367, false, (223713/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 8,9, true⟩, [9, 17, 77, 78, 58, 26], ⟨689, false, (599947/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [58, 41, 37, 44, 77, 71, 46], ⟨378, true, (48593/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 1,6, false⟩, [58, 23, 74, 76, 75, 44, 68], ⟨167, true, (26407/250000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 0,2, false⟩, [28, 9, 71, 44, 87, 35, 34], ⟨27, true, (192277/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 0,1, false⟩, [29, 10, 72, 45, 65, 59], ⟨17, false, (453207/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [28, 10, 11, 70, 35, 52, 57], ⟨37, true, (138013/500000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 3,6, true⟩, [29, 11, 12, 71, 43, 9, 24], ⟨367, true, (21221/125000)⟩⟩]
def state22 : List Endpoint := [⟨367, true, (21221/125000)⟩, ⟨37, true, (138013/500000)⟩, ⟨17, false, (453207/1000000)⟩, ⟨27, true, (192277/1000000)⟩, ⟨167, true, (26407/250000)⟩, ⟨378, true, (48593/500000)⟩, ⟨689, false, (599947/1000000)⟩, ⟨367, false, (223713/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨367, true, (21221/125000)⟩, ⟨37, true, (138013/500000)⟩, ⟨17, false, (453207/1000000)⟩, ⟨27, true, (192277/1000000)⟩, ⟨167, true, (26407/250000)⟩, ⟨378, true, (48593/500000)⟩, ⟨689, false, (599947/1000000)⟩, ⟨367, false, (223713/1000000)⟩, ⟨236, true, (145293/1000000)⟩, ⟨36, true, (12063/62500)⟩, ⟨26, true, (4399/40000)⟩, ⟨789, true, (129447/1000000)⟩, ⟨457, true, (2869/25000)⟩, ⟨137, false, (216897/1000000)⟩, ⟨78, false, (370909/1000000)⟩, ⟨37, false, (392551/1000000)⟩, ⟨36, false, (61433/200000)⟩, ⟨678, true, (25927/200000)⟩, ⟨679, true, (20179/125000)⟩, ⟨369, true, (429097/1000000)⟩, ⟨347, true, (86297/500000)⟩, ⟨15, true, (76249/200000)⟩, ⟨239, false, (23181/31250)⟩, ⟨278, true, (27493/200000)⟩, ⟨136, true, (95893/500000)⟩, ⟨269, true, (22199/125000)⟩, ⟨137, true, (68781/500000)⟩, ⟨389, true, (5877/50000)⟩, ⟨38, true, (1327/12500)⟩, ⟨239, true, (160993/500000)⟩, ⟨169, false, (106957/500000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨39, false, (52244304203/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (141943953/251000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨178, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 15, 17, 19, 21, 22, 24, 25, 26, 36, 41, 42, 44, 46, 48, 53, 54, 56, 61, 64, 65, 67, 69, 70, 71, 72, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 91] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(6,8,9), 7, 2,3, false⟩, [6, 11, 18, 17, 8, 45, 29], ⟨237, true, (153761/1000000)⟩⟩, ⟨.polynomial 0, [48, 1], ⟨39, true, (384809/500000)⟩⟩, ⟨.polynomial 57, [49, 19], ⟨89, true, (145897/200000)⟩⟩, ⟨.polynomial 59, [13, 49, 28], ⟨29, true, (380567/1000000)⟩⟩, ⟨.polynomial 60, [5, 54, 24], ⟨34, true, (27081/50000)⟩⟩, ⟨.polynomial 88, [14, 54, 29], ⟨13, true, (238897/500000)⟩⟩, ⟨.polynomial 89, [39, 15, 52], ⟨369, false, (271627/500000)⟩⟩, ⟨.polynomial 1, [40, 8, 45], ⟨79, false, (115059/250000)⟩⟩]
def state23 : List Endpoint := [⟨79, false, (115059/250000)⟩, ⟨369, false, (271627/500000)⟩, ⟨13, true, (238897/500000)⟩, ⟨34, true, (27081/50000)⟩, ⟨29, true, (380567/1000000)⟩, ⟨89, true, (145897/200000)⟩, ⟨39, true, (384809/500000)⟩, ⟨237, true, (153761/1000000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 63, [57, 55, 12], ⟨17, true, (72907/250000)⟩⟩, ⟨.polynomial 65, [56, 55, 27], ⟨79, true, (43429/125000)⟩⟩, ⟨.polynomial 66, [9, 51, 48], ⟨239, true, (339761/1000000)⟩⟩, ⟨.polynomial 90, [34, 52, 22], ⟨289, true, (44989/125000)⟩⟩, ⟨.polynomial 3, [63, 9, 8, 40, 45], ⟨28, true, (130529/1000000)⟩⟩, ⟨.polynomial 91, [16, 59, 9, 60, 5], ⟨26, true, (57877/500000)⟩⟩, ⟨.polynomial 72, [15, 60, 12, 61, 6], ⟨36, true, (211293/1000000)⟩⟩, ⟨.polynomial 8, [66, 42, 13, 60, 37], ⟨38, true, (13903/125000)⟩⟩]
def state24 : List Endpoint := [⟨38, true, (13903/125000)⟩, ⟨36, true, (211293/1000000)⟩, ⟨26, true, (57877/500000)⟩, ⟨28, true, (130529/1000000)⟩, ⟨289, true, (44989/125000)⟩, ⟨239, true, (339761/1000000)⟩, ⟨79, true, (43429/125000)⟩, ⟨17, true, (72907/250000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 75, [10, 21, 0, 42, 31], ⟨138, true, (78633/500000)⟩⟩, ⟨.polynomial 92, [2, 55, 15, 17, 10], ⟨37, true, (138339/500000)⟩⟩, ⟨.polynomial 93, [65, 37, 64, 18, 34], ⟨679, true, (181317/1000000)⟩⟩, ⟨.polynomial 94, [1, 56, 10, 24, 32], ⟨78, true, (249303/1000000)⟩⟩, ⟨.polynomial 95, [0, 58, 10, 25, 35], ⟨789, true, (72539/500000)⟩⟩, ⟨.polynomial 96, [12, 0, 11, 58, 35], ⟨179, true, (201181/1000000)⟩⟩, ⟨.polynomial 78, [66, 4, 34, 73, 65, 17, 56], ⟨247, true, (60181/500000)⟩⟩, ⟨.polynomial 97, [60, 8, 28, 72, 6, 70, 36], ⟨68, true, (199699/1000000)⟩⟩]
def state25 : List Endpoint := [⟨68, true, (199699/1000000)⟩, ⟨247, true, (60181/500000)⟩, ⟨179, true, (201181/1000000)⟩, ⟨789, true, (72539/500000)⟩, ⟨78, true, (249303/1000000)⟩, ⟨679, true, (181317/1000000)⟩, ⟨37, true, (138339/500000)⟩, ⟨138, true, (78633/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 24, [61, 22, 29, 72, 7, 14, 56], ⟨137, true, (15431/100000)⟩⟩, ⟨.polynomial 98, [74, 63, 71, 0, 73, 25, 40], ⟨169, true, (9881/100000)⟩⟩, ⟨.polynomial 99, [65, 76, 47, 46, 20, 38, 60], ⟨147, true, (19383/100000)⟩⟩, ⟨.polynomial 30, [78, 1, 16, 76, 25, 69, 62], ⟨136, true, (198689/1000000)⟩⟩, ⟨.polynomial 31, [15, 2, 16, 77, 25, 70, 63], ⟨168, true, (5049/25000)⟩⟩, ⟨.polynomial 80, [80, 7, 18, 20, 25, 4, 62], ⟨127, true, (106431/500000)⟩⟩, ⟨.polynomial 38, [15, 79, 2], ⟨13, true, (251491/500000)⟩⟩, ⟨.polynomial 83, [16, 64, 77], ⟨369, false, (524969/1000000)⟩⟩]
def state26 : List Endpoint := [⟨369, false, (524969/1000000)⟩, ⟨13, true, (251491/500000)⟩, ⟨127, true, (106431/500000)⟩, ⟨168, true, (5049/25000)⟩, ⟨136, true, (198689/1000000)⟩, ⟨147, true, (19383/100000)⟩, ⟨169, true, (9881/100000)⟩, ⟨137, true, (15431/100000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨369, false, (524969/1000000)⟩, ⟨13, true, (251491/500000)⟩, ⟨127, true, (106431/500000)⟩, ⟨168, true, (5049/25000)⟩, ⟨136, true, (198689/1000000)⟩, ⟨147, true, (19383/100000)⟩, ⟨137, true, (15431/100000)⟩, ⟨68, true, (199699/1000000)⟩, ⟨247, true, (60181/500000)⟩, ⟨179, true, (201181/1000000)⟩, ⟨789, true, (72539/500000)⟩, ⟨679, true, (181317/1000000)⟩, ⟨138, true, (78633/500000)⟩, ⟨38, true, (13903/125000)⟩, ⟨36, true, (211293/1000000)⟩, ⟨26, true, (57877/500000)⟩, ⟨239, true, (339761/1000000)⟩, ⟨39, true, (384809/500000)⟩, ⟨237, true, (153761/1000000)⟩, ⟨17, false, (453207/1000000)⟩, ⟨367, false, (223713/1000000)⟩, ⟨169, false, (106957/500000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨39, false, (52244304203/63001000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨178, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 15, 16, 17, 18, 21, 30, 31, 34, 39, 62, 63, 64, 65, 68, 69, 70, 72, 74, 77, 78, 79, 80, 81] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 44, [32, 31, 11], ⟨79, true, (367317/1000000)⟩⟩, ⟨.polynomial 84, [8, 32, 24], ⟨689, false, (145949/250000)⟩⟩, ⟨.polynomial 100, [6, 8, 22], ⟨167, true, (64643/500000)⟩⟩, ⟨.polynomial 86, [7, 3, 24], ⟨139, false, (270097/500000)⟩⟩, ⟨.polynomial 47, [10, 31, 13], ⟨139, true, (448491/1000000)⟩⟩, ⟨.polynomial 47, [11, 1, 32], ⟨179, false, (73221/250000)⟩⟩, ⟨.polynomial 87, [9, 27, 4], ⟨189, false, (2383/4000)⟩⟩, ⟨.polynomial 51, [8, 26], ⟨37, true, (35019/125000)⟩⟩]
def state27 : List Endpoint := [⟨37, true, (35019/125000)⟩, ⟨189, false, (2383/4000)⟩, ⟨179, false, (73221/250000)⟩, ⟨139, true, (448491/1000000)⟩, ⟨139, false, (270097/500000)⟩, ⟨167, true, (64643/500000)⟩, ⟨689, false, (145949/250000)⟩, ⟨79, true, (367317/1000000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [33, 37, 42, 23, 0, 26, 14], ⟨367, true, (45257/250000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,8, false⟩, [34, 38, 43, 24, 22, 39, 21], ⟨368, true, (57037/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [35, 39, 44, 25, 27, 26, 5], ⟨369, true, (230519/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 0,3, true⟩, [35, 0, 42, 25, 35], ⟨36, false, (34403/125000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 0,9, false⟩, [36, 1, 43, 26, 36], ⟨69, false, (156931/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,8, true⟩, [37, 40, 12, 5, 26, 36], ⟨78, false, (340693/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,9, false⟩, [38, 41, 13, 6, 38], ⟨79, false, (45611/100000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 3,1, false⟩, [39, 42, 14, 7, 16, 11], ⟨137, false, (22991/125000)⟩⟩]
def state28 : List Endpoint := [⟨137, false, (22991/125000)⟩, ⟨79, false, (45611/100000)⟩, ⟨78, false, (340693/1000000)⟩, ⟨69, false, (156931/1000000)⟩, ⟨36, false, (34403/125000)⟩, ⟨369, true, (230519/500000)⟩, ⟨368, true, (57037/500000)⟩, ⟨367, true, (45257/250000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(0,3,9), 7, 1,9, true⟩, [40, 43, 15, 8, 49, 11], ⟨179, true, (104543/500000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 0,3, false⟩, [2, 28, 48, 49, 9, 34], ⟨36, true, (107023/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [40, 23, 20, 26, 48, 46, 30], ⟨378, true, (4073/40000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 0,9, false⟩, [19, 30, 46, 10, 43, 6], ⟨79, false, (212099/500000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [13, 30, 3, 46, 21, 33, 37], ⟨37, true, (77351/250000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 3,6, true⟩, [14, 31, 4, 47, 25, 11, 10], ⟨367, true, (94421/500000)⟩⟩, ⟨.polynomial 0, [54, 0], ⟨39, true, (197173/250000)⟩⟩, ⟨.polynomial 89, [47, 5, 54], ⟨369, false, (65277/125000)⟩⟩]
def state29 : List Endpoint := [⟨369, false, (65277/125000)⟩, ⟨39, true, (197173/250000)⟩, ⟨367, true, (94421/500000)⟩, ⟨37, true, (77351/250000)⟩, ⟨79, false, (212099/500000)⟩, ⟨378, true, (4073/40000)⟩, ⟨36, true, (107023/500000)⟩, ⟨179, true, (104543/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨369, false, (65277/125000)⟩, ⟨39, true, (197173/250000)⟩, ⟨367, true, (94421/500000)⟩, ⟨37, true, (77351/250000)⟩, ⟨79, false, (212099/500000)⟩, ⟨378, true, (4073/40000)⟩, ⟨137, false, (22991/125000)⟩, ⟨78, false, (340693/1000000)⟩, ⟨36, false, (34403/125000)⟩, ⟨179, false, (73221/250000)⟩, ⟨167, true, (64643/500000)⟩, ⟨178, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 8, 10, 12, 18, 21, 50, 51, 55, 56, 58] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 63, [15, 14, 10], ⟨17, true, (157643/500000)⟩⟩, ⟨.polynomial 72, [4, 14, 2, 15, 5], ⟨36, true, (240743/1000000)⟩⟩, ⟨.polynomial 72, [5, 15, 3, 16, 10], ⟨79, true, (371053/1000000)⟩⟩, ⟨.polynomial 92, [1, 15, 4, 5, 3], ⟨37, true, (328077/1000000)⟩⟩, ⟨.polynomial 94, [0, 15, 3, 9, 11], ⟨137, true, (183787/1000000)⟩⟩, ⟨.polynomial 94, [12, 11, 4, 10, 16], ⟨37, false, (20537/62500)⟩⟩, ⟨.polynomial 12, [5, 18, 3, 1, 15], ⟨37, true, (41619/125000)⟩⟩]
def state30 : List Endpoint := [⟨37, true, (41619/125000)⟩, ⟨37, false, (20537/62500)⟩, ⟨137, true, (183787/1000000)⟩, ⟨37, true, (328077/1000000)⟩, ⟨79, true, (371053/1000000)⟩, ⟨36, true, (240743/1000000)⟩, ⟨17, true, (157643/500000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : BoundsRpmppp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds true (Bracket.eval W (2,1,6)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : False := by
  have hs := signs_hold p hc hbox hAFP hAEQ hAPS hBEQ hBFQ hBHP hCQS hHQR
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
  have hkept12 := retain_endpoints hstate11 retainChecked12
  have hstate12 := replayWithCorners_sound hs hx hr hkept12 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hkept16 := retain_endpoints hstate15 retainChecked16
  have hstate16 := replayWithCorners_sound hs hx hr hkept16 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hkept20 := retain_endpoints hstate19 retainChecked20
  have hstate20 := replayWithCorners_sound hs hx hr hkept20 checked20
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
  have hkept30 := retain_endpoints hstate29 retainChecked30
  have hstate30 := replayWithCorners_sound hs hx hr hkept30 checked30
  exact false_of_endpoints (index := areaIndex (0,3,7))
    (l := 0) (u := 1) (low := (41619/125000)) (high := (20537/62500))
    hstate30 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds true (Bracket.eval W (2,1,6)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : False := by
  have hbox := BoundsRpmppp.bounds_hold p hc  hAFP hAEQ hAPS hBEQ hBFQ
  exact Stage0.excluded p hc hbox hAFP hAEQ hAPS hBEQ hBFQ hBHP hCQS hHQR

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rpmppppmm
