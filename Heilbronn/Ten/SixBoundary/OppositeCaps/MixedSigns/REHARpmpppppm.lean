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

/-! The scalar contradiction of the HA/RE route Rpmpppppm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rpmpppppm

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

def facts : List SFact := [Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (6,9,2) false, Bracket.fact (5,7,0) false, Bracket.fact (6,4,0) false, Bracket.fact (6,8,1) true, Bracket.fact (7,2,9) false, Bracket.fact (3,7,5) false, Bracket.fact (7,9,4) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,5) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) true, Bracket.fact (0,4,7) false, Bracket.fact (0,6,9) true, Bracket.fact (2,4,7) true, Bracket.fact (2,5,7) true, Bracket.fact (2,1,6) true, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : BoundsRpmppp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds true (Bracket.eval W (2,1,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) true :: Bracket.fact (0,4,7) false :: Bracket.fact (0,6,9) true :: Bracket.fact (2,4,7) true :: Bracket.fact (2,5,7) true :: Bracket.fact (2,1,6) true :: Bracket.fact (3,7,9) true :: Bracket.fact (1,7,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) true hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) false hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,9) true hAPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) true hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) true hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb17 := (Bracket.fact (5,7,0) false) :: (Bracket.fact (6,4,0) false) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (7,2,9) false) :: (Bracket.fact (3,7,5) false) :: (Bracket.fact (7,9,4) false) :: (Bracket.fact (2,7,8) false) :: (Bracket.fact (2,6,5) false) :: tb9
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central false, .hull 3, false, false⟩, ⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨4, .central true, .hull 2, .hull 4, false, false⟩, ⟨5, .hull 5, .central true, .hull 4, false, false⟩, ⟨6, .central true, .hull 3, .hull 4, false, false⟩, ⟨7, .hull 4, .central false, .hull 2, false, true⟩, ⟨0, .central false, .hull 4, .hull 5, false, false⟩, ⟨0, .hull 5, .central true, .hull 4, false, false⟩]) ht9 (by rfl)
  let tb20 := (Bracket.fact (6,9,8) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (6,9,2) false) :: tb17
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨1, .central false, .hull 5, .hull 6, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨3, .central false, .hull 3, .hull 4, false, false⟩]) ht17 (by rfl)
  exact ht20

def seeds : List Endpoint := [⟨158, false, (2071288247/2520040000)⟩, ⟨148, false, (189/251)⟩, ⟨146, false, (32841971/62750000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨17, false, (128252943/251000000)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (62423403/125500000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010428613/31500500000)⟩, ⟨29, false, (141943953/251000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨346, true, (279/1000)⟩, ⟨134, true, (22562911/50200000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (279/1000)⟩, ⟨125, true, (3545337031073/10040000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (279/1000)⟩, ⟨124, true, (26908104513/55000000000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (5490071387/31500500000)⟩, ⟨39, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (2071288247/2520040000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((2071288247/2520040000))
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
    cap_seed hs (4,1,6) true (32841971/62750000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 4 1 6 true
              [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6])] ((32841971/62750000))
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
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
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
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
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
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,5,1) 6
def clause : Clause := [[(1,[15]), (-1,[56]), (-1,[156]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,3,5,1,6⟩
def clause : Clause := [[(-1,[35, 16]), (-1,[13, 56]), (1,[36, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨1,2,4,6,9⟩
def clause : Clause := [[(-1,[124, 169]), (-1,[126, 149]), (1,[129, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨1,3,5,6,9⟩
def clause : Clause := [[(-1,[135, 169]), (-1,[136, 159]), (1,[139, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.six 0 3 5 1 7 8
def clause : Clause := [[(-1,[157, 38]), (-1,[178, 35]), (-1,[578, 13]), (1,[158, 37])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.six 0 4 2 5 7 9
def clause : Clause := [[(-1,[257, 49]), (1,[579, 24]), (-1,[279, 45]), (-1,[259, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 0 5 2 1 6 9
def clause : Clause := [[(-1,[126, 59]), (-1,[169, 25]), (1,[269, 15]), (-1,[129, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 0 7 3 4 5 1
def clause : Clause := [[(-1,[345, 17]), (-1,[145, 37]), (-1,[135, 47]), (1,[134, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 0 9 2 4 1 6
def clause : Clause := [[(-1,[124, 69]), (1,[146, 29]), (-1,[126, 49]), (-1,[246, 19])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 0 9 2 5 1 6
def clause : Clause := [[(-1,[125, 69]), (1,[156, 29]), (-1,[126, 59]), (-1,[256, 19])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 2 5 0 3 7 9
def clause : Clause := [[(1,[37, 259]), (-1,[379, 25]), (-1,[79, 235]), (-1,[39, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 2 5 0 4 1 7
def clause : Clause := [[(-1,[14, 257]), (1,[147, 25]), (-1,[17, 245]), (-1,[47, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 2 5 0 4 7 9
def clause : Clause := [[(-1,[47, 259]), (1,[479, 25]), (-1,[79, 245]), (-1,[49, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 2 1 0 4 6 9
def clause : Clause := [[(-1,[46, 129]), (1,[469, 12]), (-1,[69, 124]), (-1,[49, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 2 1 0 5 6 9
def clause : Clause := [[(-1,[56, 129]), (1,[569, 12]), (-1,[69, 125]), (-1,[59, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 1 0 6 7 9
def clause : Clause := [[(-1,[67, 129]), (1,[679, 12]), (-1,[79, 126]), (-1,[69, 127])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 5 0 1 7 8
def clause : Clause := [[(-1,[17, 358]), (-1,[178, 35]), (1,[78, 135]), (-1,[18, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 1 6 0 2 3 5
def clause : Clause := [[(-1,[23, 156]), (-1,[235, 16]), (-1,[35, 126]), (1,[25, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (0,3,4,7)
def clause : Clause := [[(1,[34]), (-1,[47]), (-1,[37]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (0,4,6,9)
def clause : Clause := [[(-1,[46]), (-1,[69]), (1,[49]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (-1,[78]), (1,[48]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,5,1,6)
def clause : Clause := [[(1,[15]), (-1,[16]), (-1,[56]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,5,6,9)
def clause : Clause := [[(-1,[56]), (-1,[69]), (1,[59]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (1,[79]), (-1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C31

namespace C32
def rel : Relation := Relation.supportPent (0,2,3,7,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C32

namespace C33
def rel : Relation := Relation.supportPent (1,7,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C33

namespace C34
def rel : Relation := Relation.supportPent (1,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C34

namespace C35
def rel : Relation := Relation.supportPent (9,7,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C35

namespace C36
def rel : Relation := Relation.supportPent (0,3,8,7,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C36

namespace C37
def rel : Relation := Relation.supportPent (1,7,8,3,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C37

namespace C38
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C38

namespace C39
def terms : SignedPoly := [((249/1000),[]), (-1,[(4,5,9)])]
def clause : Clause := [(terms.index facts).getD []]
end C39

namespace C40
def rel : Relation := Relation.fan (0,2,4) 7
def clause : Clause := [[(1,[24]), (-1,[27]), (-1,[247]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (0,3,4) 7
def clause : Clause := [[(1,[34]), (-1,[37]), (-1,[347]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (0,4,1) 6
def clause : Clause := [[(1,[14]), (-1,[46]), (-1,[146]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (0,5,9) 6
def clause : Clause := [[(1,[59]), (-1,[56]), (-1,[569]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (0,7,9) 6
def clause : Clause := [[(1,[79]), (-1,[67]), (-1,[679]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (2,4,6) 7
def clause : Clause := [[(1,[246]), (-1,[247]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (2,5,6) 7
def clause : Clause := [[(1,[256]), (-1,[257]), (-1,[567]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (3,4,6) 7
def clause : Clause := [[(1,[346]), (-1,[347]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (4,6,8) 7
def clause : Clause := [[(1,[468]), (-1,[467]), (-1,[678]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨2,0,3,5,1⟩
def clause : Clause := [[(-1,[23, 125]), (1,[25, 123]), (-1,[12, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨1,2,5,6,9⟩
def clause : Clause := [[(-1,[125, 169]), (-1,[126, 159]), (1,[129, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.six 0 4 2 3 5 7
def clause : Clause := [[(-1,[235, 47]), (1,[357, 24]), (-1,[257, 34]), (-1,[237, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.six 0 7 2 4 5 1
def clause : Clause := [[(-1,[245, 17]), (-1,[145, 27]), (-1,[125, 47]), (1,[124, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.six 7 8 0 3 4 1
def clause : Clause := [[(-1,[34, 178]), (1,[134, 78]), (-1,[14, 378]), (-1,[13, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (0,2,6,9)
def clause : Clause := [[(-1,[26]), (-1,[69]), (1,[29]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.supportPent (9,5,4,7,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C61

namespace C62
def rel : Relation := Relation.supportPent (4,8,3,2,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C62

namespace C63
def rel : Relation := Relation.fan (0,2,1) 6
def clause : Clause := [[(1,[12]), (-1,[26]), (-1,[126]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (0,2,9) 6
def clause : Clause := [[(1,[29]), (-1,[26]), (-1,[269]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨0,2,5,6,9⟩
def clause : Clause := [[(-1,[25, 69]), (1,[26, 59]), (-1,[29, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨3,0,2,4,8⟩
def clause : Clause := [[(-1,[23, 348]), (-1,[34, 238]), (1,[38, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨3,0,5,1,8⟩
def clause : Clause := [[(1,[35, 138]), (-1,[13, 358]), (-1,[38, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.supportPent (6,2,3,8,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C68

namespace C69
def rel : Relation := Relation.six 5 7 2 4 6 8
def clause : Clause := [[(1,[246, 578]), (-1,[468, 257]), (-1,[268, 457]), (-1,[248, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨2,0,3,5,9⟩
def clause : Clause := [[(-1,[23, 259]), (1,[25, 239]), (-1,[29, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 0 3 2 4 5 7
def clause : Clause := [[(-1,[245, 37]), (-1,[457, 23]), (-1,[257, 34]), (1,[247, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.affine (0,2,4,7)
def clause : Clause := [[(1,[24]), (-1,[47]), (-1,[27]), (-1,[247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(1,[246]), (-1,[267]), (-1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.affine (0,2,1,6)
def clause : Clause := [[(1,[12]), (-1,[16]), (-1,[26]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,2,3,7,1) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,7,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,7,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,3,8,7,1) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,7,8,3,0) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C38.terms (by simpa [C38.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C39.terms (by
      have hO := p.occupied_ear 7 0 (by decide) (triangleTests_sound (a := 1) (b := 0) (c := 2) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 7) (j := 4) (by decide) hO
      change sarea (W 4) (W 5) (W 9) < 249/1000 at hcap
      norm_num [C39.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (9,5,4,7,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,8,3,2,6) false (by decide +kernel) (by decide +kernel),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (6,2,3,8,4) true (by decide +kernel) (by decide +kernel),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [13, 72, 70], ⟨156, false, (47399/100000)⟩⟩, ⟨.polynomial 1, [82, 71, 81, 73, 14], ⟨36, true, (2279/20000)⟩⟩, ⟨.polynomial 2, [89, 61, 86, 65, 25], ⟨123, true, (20709/200000)⟩⟩, ⟨.polynomial 3, [90, 43, 84, 64, 19], ⟨235, true, (58211/500000)⟩⟩, ⟨.polynomial 4, [63, 29, 56, 35, 6], ⟨129, true, (51729/500000)⟩⟩, ⟨.polynomial 5, [47, 30, 44, 32, 4], ⟨139, true, (30543/250000)⟩⟩, ⟨.polynomial 6, [34, 85, 30, 87, 32, 86, 6], ⟨37, true, (51011/500000)⟩⟩, ⟨.polynomial 7, [61, 80, 55, 84, 60, 81, 30], ⟨579, true, (98699/1000000)⟩⟩]
def state0 : List Endpoint := [⟨579, true, (98699/1000000)⟩, ⟨37, true, (51011/500000)⟩, ⟨139, true, (30543/250000)⟩, ⟨129, true, (51729/500000)⟩, ⟨235, true, (58211/500000)⟩, ⟨123, true, (20709/200000)⟩, ⟨36, true, (2279/20000)⟩, ⟨156, false, (47399/100000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [60, 79, 33, 93, 3, 80, 21], ⟨269, true, (46603/500000)⟩⟩, ⟨.polynomial 9, [56, 78, 44, 2, 51, 83, 15], ⟨57, true, (109889/1000000)⟩⟩, ⟨.polynomial 10, [69, 75, 62, 83, 68, 77, 30], ⟨146, true, (8611/50000)⟩⟩, ⟨.polynomial 11, [67, 76, 63, 82, 66, 78, 31], ⟨156, true, (29967/200000)⟩⟩, ⟨.polynomial 12, [48, 97, 76, 8, 90, 66, 19], ⟨37, true, (56027/500000)⟩⟩, ⟨.polynomial 13, [89, 67, 82, 73, 87, 69, 35], ⟨147, true, (30033/200000)⟩⟩, ⟨.polynomial 14, [88, 67, 78, 74, 87, 68, 36], ⟨479, true, (5607/40000)⟩⟩, ⟨.polynomial 15, [90, 10, 80, 74, 88, 67, 36], ⟨469, true, (187047/1000000)⟩⟩]
def state1 : List Endpoint := [⟨469, true, (187047/1000000)⟩, ⟨479, true, (5607/40000)⟩, ⟨147, true, (30033/200000)⟩, ⟨37, true, (56027/500000)⟩, ⟨156, true, (29967/200000)⟩, ⟨146, true, (8611/50000)⟩, ⟨57, true, (109889/1000000)⟩, ⟨269, true, (46603/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [88, 11, 81, 72, 87, 68, 37], ⟨569, true, (1973/12500)⟩⟩, ⟨.polynomial 17, [83, 12, 81, 69, 82, 68, 38], ⟨679, true, (102023/1000000)⟩⟩, ⟨.polynomial 18, [87, 58, 42, 99, 86, 59, 22], ⟨78, true, (57703/500000)⟩⟩, ⟨.polynomial 19, [106, 7, 15, 89, 100, 71, 41], ⟨136, true, (107277/1000000)⟩⟩, ⟨.polynomial 20, [7, 94, 64], ⟨34, true, (149027/500000)⟩⟩, ⟨.polynomial 21, [19, 91, 1], ⟨13, true, (314227/1000000)⟩⟩, ⟨.polynomial 22, [97, 92, 11], ⟨14, true, (17911/50000)⟩⟩, ⟨.polynomial 23, [98, 88, 7], ⟨49, true, (373047/1000000)⟩⟩]
def state2 : List Endpoint := [⟨49, true, (373047/1000000)⟩, ⟨14, true, (17911/50000)⟩, ⟨13, true, (314227/1000000)⟩, ⟨34, true, (149027/500000)⟩, ⟨136, true, (107277/1000000)⟩, ⟨78, true, (57703/500000)⟩, ⟨679, true, (102023/1000000)⟩, ⟨569, true, (1973/12500)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [98, 5, 53], ⟨48, true, (150703/500000)⟩⟩, ⟨.polynomial 25, [97, 95, 13], ⟨15, true, (67167/200000)⟩⟩, ⟨.polynomial 26, [98, 91, 9], ⟨59, true, (2149/6250)⟩⟩, ⟨.polynomial 27, [93, 92, 9], ⟨79, true, (288023/1000000)⟩⟩, ⟨.polynomial 28, [85, 76, 13], ⟨249, true, (13047/40000)⟩⟩, ⟨.polynomial 29, [83, 77, 21], ⟨259, true, (284699/1000000)⟩⟩, ⟨.polynomial 30, [71, 66, 22], ⟨359, true, (284699/1000000)⟩⟩, ⟨.polynomial 31, [6, 54], ⟨248, true, (98111/1000000)⟩⟩]
def state3 : List Endpoint := [⟨248, true, (98111/1000000)⟩, ⟨359, true, (284699/1000000)⟩, ⟨259, true, (284699/1000000)⟩, ⟨249, true, (13047/40000)⟩, ⟨79, true, (288023/1000000)⟩, ⟨59, true, (2149/6250)⟩, ⟨15, true, (67167/200000)⟩, ⟨48, true, (150703/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [116, 43], ⟨27, true, (27929/200000)⟩⟩, ⟨.polynomial 33, [102, 54], ⟨127, true, (80399/500000)⟩⟩, ⟨.polynomial 34, [102, 55], ⟨128, true, (80399/500000)⟩⟩, ⟨.polynomial 35, [7, 55], ⟨279, true, (32201/250000)⟩⟩, ⟨.polynomial 36, [14, 47], ⟨37, true, (39319/250000)⟩⟩, ⟨.polynomial 37, [106, 54], ⟨137, true, (49501/500000)⟩⟩, ⟨.polynomial 38, [12], ⟨13, true, (67167/200000)⟩⟩, ⟨.polynomial 39, [], ⟨459, false, (249/1000)⟩⟩]
def state4 : List Endpoint := [⟨459, false, (249/1000)⟩, ⟨13, true, (67167/200000)⟩, ⟨137, true, (49501/500000)⟩, ⟨37, true, (39319/250000)⟩, ⟨279, true, (32201/250000)⟩, ⟨128, true, (80399/500000)⟩, ⟨127, true, (80399/500000)⟩, ⟨27, true, (27929/200000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [62, 94, 30, 7, 19, 103, 87], ⟨347, true, (126811/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 1,9, true⟩, [63, 95, 31, 8, 108, 36, 68], ⟨179, true, (18933/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 2,4, true⟩, [63, 94, 112, 125, 65, 52], ⟨246, false, (648399/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [64, 95, 113, 126, 124, 39, 85], ⟨356, true, (293771/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [65, 96, 114, 127, 7, 106, 6], ⟨367, true, (1351/12500)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,5, false⟩, [66, 97, 115, 128, 122, 105, 80], ⟨456, true, (17797/125000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,1, false⟩, [67, 98, 116, 129, 23, 105], ⟨146, true, (90923/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,9, false⟩, [68, 99, 117, 130, 23, 18, 78], ⟨469, true, (101563/500000)⟩⟩]
def state5 : List Endpoint := [⟨469, true, (101563/500000)⟩, ⟨146, true, (90923/500000)⟩, ⟨456, true, (17797/125000)⟩, ⟨367, true, (1351/12500)⟩, ⟨356, true, (293771/1000000)⟩, ⟨246, false, (648399/1000000)⟩, ⟨179, true, (18933/200000)⟩, ⟨347, true, (126811/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨469, true, (101563/500000)⟩, ⟨146, true, (90923/500000)⟩, ⟨456, true, (17797/125000)⟩, ⟨367, true, (1351/12500)⟩, ⟨356, true, (293771/1000000)⟩, ⟨246, false, (648399/1000000)⟩, ⟨179, true, (18933/200000)⟩, ⟨347, true, (126811/1000000)⟩, ⟨459, false, (249/1000)⟩, ⟨13, true, (67167/200000)⟩, ⟨37, true, (39319/250000)⟩, ⟨279, true, (32201/250000)⟩, ⟨128, true, (80399/500000)⟩, ⟨127, true, (80399/500000)⟩, ⟨248, true, (98111/1000000)⟩, ⟨359, true, (284699/1000000)⟩, ⟨259, true, (284699/1000000)⟩, ⟨79, true, (288023/1000000)⟩, ⟨59, true, (2149/6250)⟩, ⟨15, true, (67167/200000)⟩, ⟨136, true, (107277/1000000)⟩, ⟨78, true, (57703/500000)⟩, ⟨479, true, (5607/40000)⟩, ⟨147, true, (30033/200000)⟩, ⟨156, true, (29967/200000)⟩, ⟨57, true, (109889/1000000)⟩, ⟨269, true, (46603/500000)⟩, ⟨139, true, (30543/250000)⟩, ⟨235, true, (58211/500000)⟩, ⟨123, true, (20709/200000)⟩, ⟨158, false, (2071288247/2520040000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨17, false, (128252943/251000000)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (62423403/125500000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010428613/31500500000)⟩, ⟨29, false, (141943953/251000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (279/1000)⟩, ⟨134, true, (22562911/50200000)⟩, ⟨345, true, (31/251)⟩, ⟨278, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (279/1000)⟩, ⟨124, true, (26908104513/55000000000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (5490071387/31500500000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 20, 21, 22, 28, 29, 33, 34, 36, 38, 39, 42, 44, 45, 48, 49, 51, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 93, 94, 95, 97, 98, 100, 102, 105, 106, 107, 108, 109, 111, 113, 114, 115, 117, 118, 120, 122, 123, 125, 127, 129, 130, 131, 132, 134, 135] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 5,9, false⟩, [48, 73, 85, 93, 18, 16, 54], ⟨569, true, (187959/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 1,7, true⟩, [49, 74, 86, 94, 85, 14], ⟨167, true, (94371/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,8, true⟩, [50, 75, 87, 95, 23, 73, 53], ⟨678, true, (97807/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [51, 76, 88, 96, 20, 14, 9], ⟨679, true, (143481/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 2,5, true⟩, [51, 30, 85, 97, 53, 39], ⟨256, false, (618777/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,1, false⟩, [51, 12, 92, 15, 24, 71, 65], ⟨157, true, (201861/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,6, false⟩, [52, 13, 93, 16, 92, 10, 8], ⟨567, true, (125017/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,9, false⟩, [53, 14, 94, 17, 25, 22, 64], ⟨579, true, (76557/500000)⟩⟩]
def state6 : List Endpoint := [⟨579, true, (76557/500000)⟩, ⟨567, true, (125017/1000000)⟩, ⟨157, true, (201861/1000000)⟩, ⟨256, false, (618777/1000000)⟩, ⟨679, true, (143481/1000000)⟩, ⟨678, true, (97807/1000000)⟩, ⟨167, true, (94371/1000000)⟩, ⟨569, true, (187959/1000000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,4,1), 6, 4,8, false⟩, [51, 9, 93, 96, 50, 39], ⟨468, false, (659989/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [50, 33, 94, 95, 96, 68, 32], ⟨467, true, (20211/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 3,5, true⟩, [50, 9, 91, 96, 55, 42], ⟨356, false, (735583/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 5,1, true⟩, [51, 10, 92, 97, 52, 65], ⟨156, false, (92177/200000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 2,8, false⟩, [51, 10, 94, 97, 104, 24, 83], ⟨268, true, (105339/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 1,6, false⟩, [50, 35, 24, 88, 86, 14, 65], ⟨167, true, (13257/125000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 0,9, false⟩, [50, 8, 27, 88, 61, 54, 97], ⟨79, false, (110767/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [51, 9, 28, 89, 95, 85, 84], ⟨347, true, (138341/1000000)⟩⟩]
def state7 : List Endpoint := [⟨347, true, (138341/1000000)⟩, ⟨79, false, (110767/200000)⟩, ⟨167, true, (13257/125000)⟩, ⟨268, true, (105339/1000000)⟩, ⟨156, false, (92177/200000)⟩, ⟨356, false, (735583/1000000)⟩, ⟨467, true, (20211/200000)⟩, ⟨468, false, (659989/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,5,6), 7, 4,8, true⟩, [11, 9, 88, 90, 30, 74, 71], ⟨478, true, (121987/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 1,9, true⟩, [6, 10, 20, 82, 44, 71, 69], ⟨179, true, (97957/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,2, false⟩, [49, 69, 1, 41, 113, 112, 110], ⟨27, true, (29221/200000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,6, true⟩, [50, 70, 2, 42, 95, 92, 6], ⟨267, true, (118433/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,6, true⟩, [51, 71, 3, 43, 88, 40, 83], ⟨367, true, (23657/200000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [51, 72, 74, 15, 112, 30, 111], ⟨37, true, (33977/200000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [52, 73, 75, 16, 50, 51, 101], ⟨237, true, (96843/1000000)⟩⟩, ⟨.polynomial 40, [4, 110, 98], ⟨24, true, (66421/200000)⟩⟩]
def state8 : List Endpoint := [⟨24, true, (66421/200000)⟩, ⟨237, true, (96843/1000000)⟩, ⟨37, true, (33977/200000)⟩, ⟨367, true, (23657/200000)⟩, ⟨267, true, (118433/1000000)⟩, ⟨27, true, (29221/200000)⟩, ⟨179, true, (97957/1000000)⟩, ⟨478, true, (121987/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨24, true, (66421/200000)⟩, ⟨237, true, (96843/1000000)⟩, ⟨37, true, (33977/200000)⟩, ⟨367, true, (23657/200000)⟩, ⟨267, true, (118433/1000000)⟩, ⟨27, true, (29221/200000)⟩, ⟨179, true, (97957/1000000)⟩, ⟨478, true, (121987/1000000)⟩, ⟨347, true, (138341/1000000)⟩, ⟨79, false, (110767/200000)⟩, ⟨167, true, (13257/125000)⟩, ⟨156, false, (92177/200000)⟩, ⟨356, false, (735583/1000000)⟩, ⟨467, true, (20211/200000)⟩, ⟨468, false, (659989/1000000)⟩, ⟨579, true, (76557/500000)⟩, ⟨567, true, (125017/1000000)⟩, ⟨157, true, (201861/1000000)⟩, ⟨679, true, (143481/1000000)⟩, ⟨678, true, (97807/1000000)⟩, ⟨569, true, (187959/1000000)⟩, ⟨469, true, (101563/500000)⟩, ⟨146, true, (90923/500000)⟩, ⟨456, true, (17797/125000)⟩, ⟨246, false, (648399/1000000)⟩, ⟨459, false, (249/1000)⟩, ⟨13, true, (67167/200000)⟩, ⟨279, true, (32201/250000)⟩, ⟨127, true, (80399/500000)⟩, ⟨136, true, (107277/1000000)⟩, ⟨57, true, (109889/1000000)⟩, ⟨235, true, (58211/500000)⟩, ⟨158, false, (2071288247/2520040000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨17, false, (128252943/251000000)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨38, false, (62423403/125500000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010428613/31500500000)⟩, ⟨29, false, (141943953/251000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (26908104513/55000000000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (5490071387/31500500000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 20, 21, 23, 24, 25, 26, 29, 32, 33, 35, 37, 44, 49, 52, 54, 55, 56, 57, 58, 59, 60, 62, 63, 64, 65, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 82, 83, 84, 85, 86, 87, 88, 90, 91, 94, 95, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112, 113, 114, 115, 117, 118, 120] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 41, [5, 30, 67], ⟨25, true, (174497/500000)⟩⟩, ⟨.polynomial 42, [3, 79, 9], ⟨34, true, (200613/500000)⟩⟩, ⟨.polynomial 43, [81, 78, 24], ⟨14, true, (183923/500000)⟩⟩, ⟨.polynomial 44, [82, 76, 24], ⟨49, true, (194563/500000)⟩⟩, ⟨.polynomial 45, [81, 77, 24], ⟨59, true, (373959/1000000)⟩⟩, ⟨.polynomial 46, [81, 79, 15], ⟨17, true, (36507/125000)⟩⟩, ⟨.polynomial 47, [80, 79, 24], ⟨79, true, (329481/1000000)⟩⟩, ⟨.polynomial 48, [75, 11, 20], ⟨246, true, (39061/125000)⟩⟩]
def state9 : List Endpoint := [⟨246, true, (39061/125000)⟩, ⟨79, true, (329481/1000000)⟩, ⟨17, true, (36507/125000)⟩, ⟨59, true, (373959/1000000)⟩, ⟨49, true, (194563/500000)⟩, ⟨14, true, (183923/500000)⟩, ⟨34, true, (200613/500000)⟩, ⟨25, true, (174497/500000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 49, [75, 36, 25], ⟨125, true, (455659/1000000)⟩⟩, ⟨.polynomial 50, [76, 13, 25], ⟨256, true, (6729/20000)⟩⟩, ⟨.polynomial 51, [77, 37, 25], ⟨259, true, (187459/500000)⟩⟩, ⟨.polynomial 52, [19, 14, 24], ⟨346, true, (357681/1000000)⟩⟩, ⟨.polynomial 53, [25, 19, 31], ⟨468, true, (320849/1000000)⟩⟩, ⟨.polynomial 54, [98, 4, 97, 44, 61], ⟨123, true, (108489/1000000)⟩⟩, ⟨.polynomial 55, [5, 65, 80, 67, 25], ⟨129, true, (110711/1000000)⟩⟩, ⟨.polynomial 5, [77, 66, 44, 68, 26], ⟨139, true, (64263/500000)⟩⟩]
def state10 : List Endpoint := [⟨139, true, (64263/500000)⟩, ⟨129, true, (110711/1000000)⟩, ⟨123, true, (108489/1000000)⟩, ⟨468, true, (320849/1000000)⟩, ⟨346, true, (357681/1000000)⟩, ⟨259, true, (187459/500000)⟩, ⟨256, true, (6729/20000)⟩, ⟨125, true, (455659/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 56, [47, 94, 83, 14, 17, 96, 65], ⟨357, true, (94231/1000000)⟩⟩, ⟨.polynomial 8, [83, 12, 68, 16, 2, 94, 59], ⟨269, true, (3671/31250)⟩⟩, ⟨.polynomial 57, [88, 12, 75, 23, 9, 96, 57], ⟨57, true, (122471/1000000)⟩⟩, ⟨.polynomial 10, [88, 92, 85, 15, 11, 94, 65], ⟨146, true, (97919/500000)⟩⟩, ⟨.polynomial 11, [11, 93, 86, 15, 10, 95, 66], ⟨156, true, (95881/500000)⟩⟩, ⟨.polynomial 13, [18, 88, 15, 91, 99, 12, 69], ⟨147, true, (179001/1000000)⟩⟩, ⟨.polynomial 14, [100, 11, 15, 92, 18, 89, 70], ⟨479, true, (179701/1000000)⟩⟩, ⟨.polynomial 15, [102, 8, 96, 92, 19, 89, 70], ⟨469, true, (42447/200000)⟩⟩]
def state11 : List Endpoint := [⟨469, true, (42447/200000)⟩, ⟨479, true, (179701/1000000)⟩, ⟨147, true, (179001/1000000)⟩, ⟨156, true, (95881/500000)⟩, ⟨146, true, (97919/500000)⟩, ⟨57, true, (122471/1000000)⟩, ⟨269, true, (3671/31250)⟩, ⟨357, true, (94231/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 16, [101, 9, 97, 15, 19, 90, 71], ⟨569, true, (8071/40000)⟩⟩, ⟨.polynomial 19, [110, 4, 56, 101, 107, 91, 73], ⟨136, true, (3529/31250)⟩⟩, ⟨.polynomial 58, [24, 76, 23, 85, 52, 33, 62], ⟨78, true, (64171/500000)⟩⟩, ⟨.polynomial 59, [32, 8, 94], ⟨25, true, (45197/125000)⟩⟩, ⟨.polynomial 60, [111, 101, 10], ⟨29, true, (18967/62500)⟩⟩, ⟨.polynomial 22, [108, 105, 9], ⟨14, true, (190919/500000)⟩⟩, ⟨.polynomial 23, [109, 103, 6], ⟨49, true, (79647/200000)⟩⟩, ⟨.polynomial 25, [108, 107, 10], ⟨15, true, (188881/500000)⟩⟩]
def state12 : List Endpoint := [⟨15, true, (188881/500000)⟩, ⟨49, true, (79647/200000)⟩, ⟨14, true, (190919/500000)⟩, ⟨29, true, (18967/62500)⟩, ⟨25, true, (45197/125000)⟩, ⟨78, true, (64171/500000)⟩, ⟨136, true, (3529/31250)⟩, ⟨569, true, (8071/40000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 26, [109, 105, 7], ⟨59, true, (15511/40000)⟩⟩, ⟨.polynomial 28, [101, 60, 10], ⟨249, true, (80301/200000)⟩⟩, ⟨.polynomial 33, [28, 81], ⟨127, true, (84161/500000)⟩⟩, ⟨.polynomial 35, [28, 81], ⟨279, true, (9209/62500)⟩⟩, ⟨.polynomial 61, [3, 45], ⟨579, true, (2223/12500)⟩⟩, ⟨.polynomial 62, [24, 61], ⟨248, true, (7343/62500)⟩⟩, ⟨.polynomial 38, [6], ⟨13, true, (188881/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,6, false⟩, [88, 107, 117, 44, 116, 29, 62], ⟨567, true, (34067/250000)⟩⟩]
def state13 : List Endpoint := [⟨567, true, (34067/250000)⟩, ⟨13, true, (188881/500000)⟩, ⟨248, true, (7343/62500)⟩, ⟨579, true, (2223/12500)⟩, ⟨279, true, (9209/62500)⟩, ⟨127, true, (84161/500000)⟩, ⟨249, true, (80301/200000)⟩, ⟨59, true, (15511/40000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [88, 107, 21, 45, 38, 112, 104], ⟨347, true, (141003/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,9, false⟩, [88, 107, 117, 124, 10, 7, 95], ⟨469, true, (44939/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,9, false⟩, [89, 108, 118, 125, 9, 31, 95], ⟨569, true, (108373/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,8, true⟩, [90, 109, 119, 126, 16, 108, 93], ⟨678, true, (100583/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [91, 110, 120, 127, 37, 8, 50], ⟨679, true, (79117/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 2,5, true⟩, [91, 27, 118, 128, 93, 82], ⟨256, false, (308037/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,1, false⟩, [91, 5, 124, 48, 14, 108, 103], ⟨157, true, (21267/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [89, 26, 123, 124, 132, 78, 33], ⟨236, true, (98483/1000000)⟩⟩]
def state14 : List Endpoint := [⟨236, true, (98483/1000000)⟩, ⟨157, true, (21267/100000)⟩, ⟨256, false, (308037/500000)⟩, ⟨679, true, (79117/500000)⟩, ⟨678, true, (100583/1000000)⟩, ⟨569, true, (108373/500000)⟩, ⟨469, true, (44939/200000)⟩, ⟨347, true, (141003/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨236, true, (98483/1000000)⟩, ⟨157, true, (21267/100000)⟩, ⟨256, false, (308037/500000)⟩, ⟨679, true, (79117/500000)⟩, ⟨678, true, (100583/1000000)⟩, ⟨569, true, (108373/500000)⟩, ⟨469, true, (44939/200000)⟩, ⟨347, true, (141003/1000000)⟩, ⟨567, true, (34067/250000)⟩, ⟨13, true, (188881/500000)⟩, ⟨248, true, (7343/62500)⟩, ⟨579, true, (2223/12500)⟩, ⟨279, true, (9209/62500)⟩, ⟨127, true, (84161/500000)⟩, ⟨14, true, (190919/500000)⟩, ⟨29, true, (18967/62500)⟩, ⟨25, true, (45197/125000)⟩, ⟨136, true, (3529/31250)⟩, ⟨479, true, (179701/1000000)⟩, ⟨147, true, (179001/1000000)⟩, ⟨156, true, (95881/500000)⟩, ⟨57, true, (122471/1000000)⟩, ⟨269, true, (3671/31250)⟩, ⟨357, true, (94231/1000000)⟩, ⟨139, true, (64263/500000)⟩, ⟨123, true, (108489/1000000)⟩, ⟨468, true, (320849/1000000)⟩, ⟨346, true, (357681/1000000)⟩, ⟨256, true, (6729/20000)⟩, ⟨34, true, (200613/500000)⟩, ⟨24, true, (66421/200000)⟩, ⟨367, true, (23657/200000)⟩, ⟨267, true, (118433/1000000)⟩, ⟨156, false, (92177/200000)⟩, ⟨356, false, (735583/1000000)⟩, ⟨468, false, (659989/1000000)⟩, ⟨456, true, (17797/125000)⟩, ⟨246, false, (648399/1000000)⟩, ⟨459, false, (249/1000)⟩, ⟨235, true, (58211/500000)⟩, ⟨158, false, (2071288247/2520040000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨17, false, (128252943/251000000)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨38, false, (62423403/125500000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010428613/31500500000)⟩, ⟨29, false, (141943953/251000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (26908104513/55000000000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (5490071387/31500500000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 18, 19, 20, 22, 25, 26, 27, 29, 30, 31, 32, 34, 35, 36, 38, 46, 48, 51, 52, 59, 60, 62, 71, 72, 73, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 133] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,5,9), 6, 0,2, false⟩, [49, 5, 80, 84, 16, 15], ⟨26, true, (5857/62500)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 4,7, true⟩, [50, 6, 81, 85, 86, 65, 19], ⟨467, true, (105217/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 0,9, false⟩, [48, 3, 15, 77, 56, 51, 84], ⟨79, false, (276309/500000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 4,8, true⟩, [5, 11, 35, 78, 13, 66, 29], ⟨478, true, (132811/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 1,6, false⟩, [49, 15, 16, 79, 78, 24, 63], ⟨167, true, (4493/40000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,2, false⟩, [48, 23, 71, 12, 95, 35, 20], ⟨27, true, (9739/62500)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 1,9, true⟩, [40, 14, 37, 29, 30, 67, 65], ⟨179, true, (99581/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,6, true⟩, [49, 18, 73, 30, 7, 35, 29], ⟨267, true, (521/4000)⟩⟩]
def state15 : List Endpoint := [⟨267, true, (521/4000)⟩, ⟨179, true, (99581/1000000)⟩, ⟨27, true, (9739/62500)⟩, ⟨167, true, (4493/40000)⟩, ⟨478, true, (132811/1000000)⟩, ⟨79, false, (276309/500000)⟩, ⟨467, true, (105217/1000000)⟩, ⟨26, true, (5857/62500)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(4,1,8), 7, 0,3, false⟩, [49, 66, 4, 27, 37, 17, 96], ⟨37, true, (90647/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,6, true⟩, [50, 67, 5, 28, 36, 26, 77], ⟨367, true, (25841/200000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [50, 68, 70, 11, 49, 35, 89], ⟨237, true, (48701/500000)⟩⟩, ⟨.polynomial 40, [5, 96, 87], ⟨24, true, (5341/15625)⟩⟩, ⟨.polynomial 41, [6, 33, 87], ⟨25, true, (74259/200000)⟩⟩, ⟨.polynomial 63, [12, 96, 87], ⟨12, true, (8741/31250)⟩⟩, ⟨.polynomial 64, [13, 94, 36], ⟨29, true, (38023/125000)⟩⟩, ⟨.polynomial 42, [6, 100, 22], ⟨34, true, (415297/1000000)⟩⟩]
def state16 : List Endpoint := [⟨34, true, (415297/1000000)⟩, ⟨29, true, (38023/125000)⟩, ⟨12, true, (8741/31250)⟩, ⟨25, true, (74259/200000)⟩, ⟨24, true, (5341/15625)⟩, ⟨237, true, (48701/500000)⟩, ⟨367, true, (25841/200000)⟩, ⟨37, true, (90647/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 44, [102, 96, 22], ⟨49, true, (82139/200000)⟩⟩, ⟨.polynomial 45, [101, 97, 22], ⟨59, true, (201373/500000)⟩⟩, ⟨.polynomial 46, [101, 99, 13], ⟨17, true, (11933/40000)⟩⟩, ⟨.polynomial 47, [100, 99, 22], ⟨79, true, (172117/500000)⟩⟩, ⟨.polynomial 48, [96, 12, 18], ⟨246, true, (328467/1000000)⟩⟩, ⟨.polynomial 49, [96, 34, 22], ⟨125, true, (59249/125000)⟩⟩, ⟨.polynomial 50, [97, 14, 30], ⟨256, true, (179759/500000)⟩⟩, ⟨.polynomial 51, [98, 35, 34], ⟨259, true, (52273/125000)⟩⟩]
def state17 : List Endpoint := [⟨259, true, (52273/125000)⟩, ⟨256, true, (179759/500000)⟩, ⟨125, true, (59249/125000)⟩, ⟨246, true, (328467/1000000)⟩, ⟨79, true, (172117/500000)⟩, ⟨17, true, (11933/40000)⟩, ⟨59, true, (201373/500000)⟩, ⟨49, true, (82139/200000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 52, [31, 14, 22], ⟨346, true, (15017/40000)⟩⟩, ⟨.polynomial 53, [23, 21, 29], ⟨468, true, (338611/1000000)⟩⟩, ⟨.polynomial 65, [13, 106, 11, 110, 75], ⟨26, true, (47591/500000)⟩⟩, ⟨.polynomial 54, [117, 5, 13, 66, 83], ⟨123, true, (2777/25000)⟩⟩, ⟨.polynomial 66, [118, 99, 12, 107, 79], ⟨234, true, (95037/1000000)⟩⟩, ⟨.polynomial 67, [38, 98, 117, 99, 81], ⟨138, true, (48141/500000)⟩⟩, ⟨.polynomial 55, [8, 89, 104, 91, 63], ⟨129, true, (11441/100000)⟩⟩, ⟨.polynomial 5, [101, 90, 48, 92, 64], ⟨139, true, (129667/1000000)⟩⟩]
def state18 : List Endpoint := [⟨139, true, (129667/1000000)⟩, ⟨129, true, (11441/100000)⟩, ⟨138, true, (48141/500000)⟩, ⟨234, true, (95037/1000000)⟩, ⟨123, true, (2777/25000)⟩, ⟨26, true, (47591/500000)⟩, ⟨468, true, (338611/1000000)⟩, ⟨346, true, (15017/40000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨139, true, (129667/1000000)⟩, ⟨129, true, (11441/100000)⟩, ⟨138, true, (48141/500000)⟩, ⟨234, true, (95037/1000000)⟩, ⟨123, true, (2777/25000)⟩, ⟨26, true, (47591/500000)⟩, ⟨468, true, (338611/1000000)⟩, ⟨346, true, (15017/40000)⟩, ⟨259, true, (52273/125000)⟩, ⟨256, true, (179759/500000)⟩, ⟨125, true, (59249/125000)⟩, ⟨246, true, (328467/1000000)⟩, ⟨79, true, (172117/500000)⟩, ⟨17, true, (11933/40000)⟩, ⟨59, true, (201373/500000)⟩, ⟨49, true, (82139/200000)⟩, ⟨34, true, (415297/1000000)⟩, ⟨25, true, (74259/200000)⟩, ⟨24, true, (5341/15625)⟩, ⟨237, true, (48701/500000)⟩, ⟨367, true, (25841/200000)⟩, ⟨267, true, (521/4000)⟩, ⟨179, true, (99581/1000000)⟩, ⟨27, true, (9739/62500)⟩, ⟨478, true, (132811/1000000)⟩, ⟨79, false, (276309/500000)⟩, ⟨13, true, (188881/500000)⟩, ⟨279, true, (9209/62500)⟩, ⟨14, true, (190919/500000)⟩, ⟨156, false, (92177/200000)⟩, ⟨356, false, (735583/1000000)⟩, ⟨468, false, (659989/1000000)⟩, ⟨456, true, (17797/125000)⟩, ⟨246, false, (648399/1000000)⟩, ⟨459, false, (249/1000)⟩, ⟨235, true, (58211/500000)⟩, ⟨158, false, (2071288247/2520040000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨17, false, (128252943/251000000)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨38, false, (62423403/125500000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010428613/31500500000)⟩, ⟨29, false, (141943953/251000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (26908104513/55000000000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (5490071387/31500500000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 24, 25, 26, 28, 29, 41, 44, 46, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 56, [35, 80, 70, 16, 19, 82, 53], ⟨357, true, (24067/250000)⟩⟩, ⟨.polynomial 8, [70, 15, 56, 18, 2, 80, 47], ⟨269, true, (15649/125000)⟩⟩, ⟨.polynomial 57, [75, 15, 63, 25, 12, 82, 45], ⟨57, true, (25387/200000)⟩⟩, ⟨.polynomial 10, [75, 78, 72, 18, 14, 80, 53], ⟨146, true, (202013/1000000)⟩⟩, ⟨.polynomial 11, [14, 79, 73, 18, 13, 81, 54], ⟨156, true, (40661/200000)⟩⟩, ⟨.polynomial 13, [33, 75, 18, 78, 85, 15, 57], ⟨147, true, (184817/1000000)⟩⟩, ⟨.polynomial 14, [86, 14, 18, 79, 21, 76, 58], ⟨479, true, (307/1600)⟩⟩, ⟨.polynomial 19, [92, 2, 42, 85, 91, 76, 59], ⟨136, true, (28621/250000)⟩⟩]
def state19 : List Endpoint := [⟨136, true, (28621/250000)⟩, ⟨479, true, (307/1600)⟩, ⟨147, true, (184817/1000000)⟩, ⟨156, true, (40661/200000)⟩, ⟨146, true, (202013/1000000)⟩, ⟨57, true, (25387/200000)⟩, ⟨269, true, (15649/125000)⟩, ⟨357, true, (24067/250000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 58, [24, 62, 36, 71, 34, 32, 48], ⟨78, true, (7091/50000)⟩⟩, ⟨.polynomial 59, [32, 6, 79], ⟨25, true, (375759/1000000)⟩⟩, ⟨.polynomial 60, [15, 85, 8], ⟨29, true, (156687/500000)⟩⟩, ⟨.polynomial 22, [92, 89, 7], ⟨14, true, (388013/1000000)⟩⟩, ⟨.polynomial 25, [91, 90, 7], ⟨15, true, (77861/200000)⟩⟩, ⟨.polynomial 28, [84, 40, 6], ⟨249, true, (432219/1000000)⟩⟩, ⟨.polynomial 33, [27, 65], ⟨127, true, (5373/31250)⟩⟩, ⟨.polynomial 35, [27, 65], ⟨279, true, (153941/1000000)⟩⟩]
def state20 : List Endpoint := [⟨279, true, (153941/1000000)⟩, ⟨127, true, (5373/31250)⟩, ⟨249, true, (432219/1000000)⟩, ⟨15, true, (77861/200000)⟩, ⟨14, true, (388013/1000000)⟩, ⟨29, true, (156687/500000)⟩, ⟨25, true, (375759/1000000)⟩, ⟨78, true, (7091/50000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 36, [42, 60], ⟨37, true, (189077/1000000)⟩⟩, ⟨.polynomial 61, [31, 42], ⟨579, true, (37037/200000)⟩⟩, ⟨.polynomial 68, [29, 49], ⟨268, true, (29139/250000)⟩⟩, ⟨.polynomial 62, [25, 52], ⟨248, true, (15499/125000)⟩⟩, ⟨.polynomial 38, [7], ⟨13, true, (77861/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,6, false⟩, [74, 92, 101, 44, 100, 30, 53], ⟨567, true, (17509/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [74, 92, 19, 45, 38, 25, 89], ⟨347, true, (144631/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,8, false⟩, [74, 92, 101, 28, 106, 97, 25], ⟨368, true, (2343/25000)⟩⟩]
def state21 : List Endpoint := [⟨368, true, (2343/25000)⟩, ⟨347, true, (144631/1000000)⟩, ⟨567, true, (17509/125000)⟩, ⟨13, true, (77861/200000)⟩, ⟨248, true, (15499/125000)⟩, ⟨268, true, (29139/250000)⟩, ⟨579, true, (37037/200000)⟩, ⟨37, true, (189077/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 4,9, false⟩, [75, 93, 102, 29, 39, 10, 82], ⟨469, true, (5849/25000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,9, false⟩, [76, 94, 103, 30, 39, 33, 82], ⟨569, true, (114621/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,8, true⟩, [77, 95, 104, 31, 17, 94, 80], ⟨678, true, (4139/40000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [78, 96, 105, 32, 39, 11, 49], ⟨679, true, (81871/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 2,5, true⟩, [78, 26, 103, 33, 80, 69], ⟨256, false, (307607/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,1, false⟩, [78, 6, 109, 12, 16, 94, 90], ⟨157, true, (215809/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [76, 25, 108, 109, 115, 65, 34], ⟨236, true, (3089/31250)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,2, false⟩, [76, 5, 106, 110, 21, 20], ⟨26, true, (48553/500000)⟩⟩]
def state22 : List Endpoint := [⟨26, true, (48553/500000)⟩, ⟨236, true, (3089/31250)⟩, ⟨157, true, (215809/1000000)⟩, ⟨256, false, (307607/500000)⟩, ⟨679, true, (81871/500000)⟩, ⟨678, true, (4139/40000)⟩, ⟨569, true, (114621/500000)⟩, ⟨469, true, (5849/25000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(0,5,9), 6, 4,7, true⟩, [77, 6, 107, 111, 112, 92, 25], ⟨467, true, (26733/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 0,9, false⟩, [75, 3, 18, 103, 83, 78, 110], ⟨79, false, (110453/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,8, false⟩, [76, 4, 19, 104, 108, 98, 36], ⟨378, true, (93363/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 4,8, true⟩, [6, 13, 56, 105, 15, 94, 41], ⟨478, true, (4287/31250)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 1,6, false⟩, [77, 18, 20, 106, 105, 31, 91], ⟨167, true, (2311/20000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,2, false⟩, [76, 30, 99, 14, 122, 55, 26], ⟨27, true, (6383/40000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 1,9, true⟩, [68, 16, 58, 37, 38, 95, 93], ⟨179, true, (49991/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,6, true⟩, [77, 21, 101, 38, 8, 48, 37], ⟨267, true, (13441/100000)⟩⟩]
def state23 : List Endpoint := [⟨267, true, (13441/100000)⟩, ⟨179, true, (49991/500000)⟩, ⟨27, true, (6383/40000)⟩, ⟨167, true, (2311/20000)⟩, ⟨478, true, (4287/31250)⟩, ⟨378, true, (93363/1000000)⟩, ⟨79, false, (110453/200000)⟩, ⟨467, true, (26733/250000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨267, true, (13441/100000)⟩, ⟨179, true, (49991/500000)⟩, ⟨27, true, (6383/40000)⟩, ⟨167, true, (2311/20000)⟩, ⟨478, true, (4287/31250)⟩, ⟨378, true, (93363/1000000)⟩, ⟨79, false, (110453/200000)⟩, ⟨467, true, (26733/250000)⟩, ⟨26, true, (48553/500000)⟩, ⟨157, true, (215809/1000000)⟩, ⟨679, true, (81871/500000)⟩, ⟨678, true, (4139/40000)⟩, ⟨569, true, (114621/500000)⟩, ⟨469, true, (5849/25000)⟩, ⟨368, true, (2343/25000)⟩, ⟨347, true, (144631/1000000)⟩, ⟨567, true, (17509/125000)⟩, ⟨13, true, (77861/200000)⟩, ⟨248, true, (15499/125000)⟩, ⟨268, true, (29139/250000)⟩, ⟨579, true, (37037/200000)⟩, ⟨37, true, (189077/1000000)⟩, ⟨279, true, (153941/1000000)⟩, ⟨127, true, (5373/31250)⟩, ⟨14, true, (388013/1000000)⟩, ⟨136, true, (28621/250000)⟩, ⟨147, true, (184817/1000000)⟩, ⟨57, true, (25387/200000)⟩, ⟨269, true, (15649/125000)⟩, ⟨123, true, (2777/25000)⟩, ⟨346, true, (15017/40000)⟩, ⟨156, false, (92177/200000)⟩, ⟨356, false, (735583/1000000)⟩, ⟨468, false, (659989/1000000)⟩, ⟨456, true, (17797/125000)⟩, ⟨246, false, (648399/1000000)⟩, ⟨459, false, (249/1000)⟩, ⟨235, true, (58211/500000)⟩, ⟨158, false, (2071288247/2520040000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨17, false, (128252943/251000000)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨38, false, (62423403/125500000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010428613/31500500000)⟩, ⟨29, false, (141943953/251000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (26908104513/55000000000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (5490071387/31500500000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 28, 32, 34, 37, 38, 44, 47, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(4,1,8), 7, 3,6, true⟩, [39, 56, 4, 26, 30, 25, 14], ⟨367, true, (26459/200000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [39, 57, 59, 10, 38, 30, 76], ⟨237, true, (19539/200000)⟩⟩, ⟨.polynomial 40, [4, 83, 74], ⟨24, true, (13823/40000)⟩⟩, ⟨.polynomial 41, [5, 30, 74], ⟨25, true, (37951/100000)⟩⟩, ⟨.polynomial 63, [12, 83, 74], ⟨12, true, (141553/500000)⟩⟩, ⟨.polynomial 64, [13, 81, 33], ⟨29, true, (157649/500000)⟩⟩, ⟨.polynomial 42, [27, 87, 21], ⟨34, true, (106677/250000)⟩⟩, ⟨.polynomial 44, [89, 83, 20], ⟨49, true, (10499/25000)⟩⟩]
def state24 : List Endpoint := [⟨49, true, (10499/25000)⟩, ⟨34, true, (106677/250000)⟩, ⟨29, true, (157649/500000)⟩, ⟨12, true, (141553/500000)⟩, ⟨25, true, (37951/100000)⟩, ⟨24, true, (13823/40000)⟩, ⟨237, true, (19539/200000)⟩, ⟨367, true, (26459/200000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 45, [88, 84, 20], ⟨59, true, (207621/500000)⟩⟩, ⟨.polynomial 46, [88, 86, 12], ⟨17, true, (6031/20000)⟩⟩, ⟨.polynomial 47, [87, 86, 20], ⟨79, true, (174871/500000)⟩⟩, ⟨.polynomial 48, [83, 11, 18], ⟨246, true, (167171/500000)⟩⟩, ⟨.polynomial 49, [83, 35, 21], ⟨125, true, (96149/200000)⟩⟩, ⟨.polynomial 50, [84, 13, 29], ⟨256, true, (183741/500000)⟩⟩, ⟨.polynomial 51, [85, 36, 34], ⟨259, true, (216063/500000)⟩⟩, ⟨.polynomial 52, [30, 14, 22], ⟨346, true, (191929/500000)⟩⟩]
def state25 : List Endpoint := [⟨346, true, (191929/500000)⟩, ⟨259, true, (216063/500000)⟩, ⟨256, true, (183741/500000)⟩, ⟨125, true, (96149/200000)⟩, ⟨246, true, (167171/500000)⟩, ⟨79, true, (174871/500000)⟩, ⟨17, true, (6031/20000)⟩, ⟨59, true, (207621/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 53, [23, 20, 27], ⟨468, true, (347591/1000000)⟩⟩, ⟨.polynomial 65, [13, 93, 11, 97, 64], ⟨26, true, (48953/500000)⟩⟩, ⟨.polynomial 54, [104, 5, 13, 55, 72], ⟨123, true, (112563/1000000)⟩⟩, ⟨.polynomial 66, [105, 86, 12, 94, 68], ⟨234, true, (97171/1000000)⟩⟩, ⟨.polynomial 67, [37, 85, 104, 86, 70], ⟨138, true, (97507/1000000)⟩⟩, ⟨.polynomial 55, [8, 78, 91, 80, 52], ⟨129, true, (115773/1000000)⟩⟩, ⟨.polynomial 5, [88, 79, 47, 81, 53], ⟨139, true, (129981/1000000)⟩⟩, ⟨.polynomial 56, [60, 104, 94, 16, 21, 106, 78], ⟨357, true, (2447/25000)⟩⟩]
def state26 : List Endpoint := [⟨357, true, (2447/25000)⟩, ⟨139, true, (129981/1000000)⟩, ⟨129, true, (115773/1000000)⟩, ⟨138, true, (97507/1000000)⟩, ⟨234, true, (97171/1000000)⟩, ⟨123, true, (112563/1000000)⟩, ⟨26, true, (48953/500000)⟩, ⟨468, true, (347591/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 8, [94, 15, 81, 20, 2, 104, 72], ⟨269, true, (128303/1000000)⟩⟩, ⟨.polynomial 57, [99, 15, 88, 27, 12, 106, 70], ⟨57, true, (32193/250000)⟩⟩, ⟨.polynomial 10, [99, 102, 96, 18, 14, 104, 78], ⟨146, true, (102251/500000)⟩⟩, ⟨.polynomial 11, [14, 103, 97, 18, 13, 105, 79], ⟨156, true, (10389/50000)⟩⟩, ⟨.polynomial 13, [52, 99, 18, 102, 109, 15, 82], ⟨147, true, (187311/1000000)⟩⟩, ⟨.polynomial 14, [110, 14, 18, 103, 21, 100, 83], ⟨479, true, (39257/200000)⟩⟩, ⟨.polynomial 69, [13, 101, 49, 92, 48, 46, 65], ⟨578, true, (46679/500000)⟩⟩, ⟨.polynomial 19, [117, 3, 68, 110, 116, 101, 85], ⟨136, true, (115087/1000000)⟩⟩]
def state27 : List Endpoint := [⟨136, true, (115087/1000000)⟩, ⟨578, true, (46679/500000)⟩, ⟨479, true, (39257/200000)⟩, ⟨147, true, (187311/1000000)⟩, ⟨156, true, (10389/50000)⟩, ⟨146, true, (102251/500000)⟩, ⟨57, true, (32193/250000)⟩, ⟨269, true, (128303/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 58, [25, 88, 56, 37, 49, 36, 74], ⟨78, true, (73769/500000)⟩⟩, ⟨.polynomial 59, [35, 7, 104], ⟨25, true, (381347/1000000)⟩⟩, ⟨.polynomial 60, [16, 110, 9], ⟨29, true, (319209/1000000)⟩⟩, ⟨.polynomial 22, [117, 114, 8], ⟨14, true, (195251/500000)⟩⟩, ⟨.polynomial 25, [116, 115, 8], ⟨15, true, (19689/50000)⟩⟩, ⟨.polynomial 28, [109, 59, 7], ⟨249, true, (221613/500000)⟩⟩, ⟨.polynomial 33, [28, 91], ⟨127, true, (86897/500000)⟩⟩, ⟨.polynomial 35, [28, 91], ⟨279, true, (39101/250000)⟩⟩]
def state28 : List Endpoint := [⟨279, true, (39101/250000)⟩, ⟨127, true, (86897/500000)⟩, ⟨249, true, (221613/500000)⟩, ⟨15, true, (19689/50000)⟩, ⟨14, true, (195251/500000)⟩, ⟨29, true, (319209/1000000)⟩, ⟨25, true, (381347/1000000)⟩, ⟨78, true, (73769/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨279, true, (39101/250000)⟩, ⟨127, true, (86897/500000)⟩, ⟨249, true, (221613/500000)⟩, ⟨15, true, (19689/50000)⟩, ⟨14, true, (195251/500000)⟩, ⟨29, true, (319209/1000000)⟩, ⟨25, true, (381347/1000000)⟩, ⟨78, true, (73769/500000)⟩, ⟨136, true, (115087/1000000)⟩, ⟨578, true, (46679/500000)⟩, ⟨479, true, (39257/200000)⟩, ⟨147, true, (187311/1000000)⟩, ⟨156, true, (10389/50000)⟩, ⟨57, true, (32193/250000)⟩, ⟨269, true, (128303/1000000)⟩, ⟨357, true, (2447/25000)⟩, ⟨139, true, (129981/1000000)⟩, ⟨138, true, (97507/1000000)⟩, ⟨234, true, (97171/1000000)⟩, ⟨123, true, (112563/1000000)⟩, ⟨26, true, (48953/500000)⟩, ⟨468, true, (347591/1000000)⟩, ⟨346, true, (191929/500000)⟩, ⟨259, true, (216063/500000)⟩, ⟨256, true, (183741/500000)⟩, ⟨246, true, (167171/500000)⟩, ⟨79, true, (174871/500000)⟩, ⟨59, true, (207621/500000)⟩, ⟨49, true, (10499/25000)⟩, ⟨34, true, (106677/250000)⟩, ⟨24, true, (13823/40000)⟩, ⟨367, true, (26459/200000)⟩, ⟨267, true, (13441/100000)⟩, ⟨179, true, (49991/500000)⟩, ⟨27, true, (6383/40000)⟩, ⟨79, false, (110453/200000)⟩, ⟨13, true, (77861/200000)⟩, ⟨156, false, (92177/200000)⟩, ⟨356, false, (735583/1000000)⟩, ⟨468, false, (659989/1000000)⟩, ⟨456, true, (17797/125000)⟩, ⟨246, false, (648399/1000000)⟩, ⟨459, false, (249/1000)⟩, ⟨235, true, (58211/500000)⟩, ⟨158, false, (2071288247/2520040000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨17, false, (128252943/251000000)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨38, false, (62423403/125500000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010428613/31500500000)⟩, ⟨29, false, (141943953/251000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (26908104513/55000000000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (5490071387/31500500000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 31, 32, 33, 37, 39, 40, 41, 42, 46, 57, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.polynomial 36, [36, 52], ⟨37, true, (97427/500000)⟩⟩, ⟨.polynomial 61, [28, 36], ⟨579, true, (95537/500000)⟩⟩, ⟨.polynomial 68, [27, 41], ⟨268, true, (118641/1000000)⟩⟩, ⟨.polynomial 62, [24, 44], ⟨248, true, (1591/12500)⟩⟩, ⟨.polynomial 38, [7], ⟨13, true, (19689/50000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,6, false⟩, [66, 82, 91, 39, 90, 29, 45], ⟨567, true, (70707/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [66, 82, 19, 40, 35, 24, 79], ⟨347, true, (147677/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,8, false⟩, [66, 82, 91, 27, 96, 87, 24], ⟨368, true, (47009/500000)⟩⟩]
def state29 : List Endpoint := [⟨368, true, (47009/500000)⟩, ⟨347, true, (147677/1000000)⟩, ⟨567, true, (70707/500000)⟩, ⟨13, true, (19689/50000)⟩, ⟨248, true, (1591/12500)⟩, ⟨268, true, (118641/1000000)⟩, ⟨579, true, (95537/500000)⟩, ⟨37, true, (97427/500000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 4,9, false⟩, [67, 83, 92, 28, 36, 10, 73], ⟨469, true, (23831/100000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,9, false⟩, [68, 84, 93, 29, 36, 32, 73], ⟨569, true, (46983/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,8, true⟩, [69, 85, 94, 30, 17, 84, 72], ⟨678, true, (52351/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [70, 86, 95, 31, 37, 11, 44], ⟨679, true, (82841/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 2,5, true⟩, [70, 26, 93, 32, 72, 61], ⟨256, false, (614867/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,1, false⟩, [70, 6, 99, 12, 16, 84, 81], ⟨157, true, (21759/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [68, 26, 98, 99, 105, 57, 33], ⟨236, true, (99057/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,2, false⟩, [68, 5, 96, 100, 21, 20], ⟨26, true, (24679/250000)⟩⟩]
def state30 : List Endpoint := [⟨26, true, (24679/250000)⟩, ⟨236, true, (99057/1000000)⟩, ⟨157, true, (21759/100000)⟩, ⟨256, false, (614867/1000000)⟩, ⟨679, true, (82841/500000)⟩, ⟨678, true, (52351/500000)⟩, ⟨569, true, (46983/200000)⟩, ⟨469, true, (23831/100000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,5,9), 6, 4,7, true⟩, [69, 6, 97, 101, 102, 83, 26], ⟨467, true, (53777/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 0,9, false⟩, [67, 3, 18, 93, 75, 70, 100], ⟨79, false, (110413/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,8, false⟩, [68, 4, 19, 94, 98, 88, 35], ⟨378, true, (93499/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 4,8, true⟩, [6, 13, 51, 95, 15, 85, 40], ⟨478, true, (139391/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 1,6, false⟩, [69, 18, 20, 96, 95, 32, 83], ⟨167, true, (116841/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,2, false⟩, [68, 31, 90, 14, 112, 51, 26], ⟨27, true, (161853/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 1,9, true⟩, [60, 16, 53, 37, 38, 86, 85], ⟨179, true, (100109/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,6, true⟩, [69, 21, 92, 38, 8, 47, 37], ⟨267, true, (136011/1000000)⟩⟩]
def state31 : List Endpoint := [⟨267, true, (136011/1000000)⟩, ⟨179, true, (100109/1000000)⟩, ⟨27, true, (161853/1000000)⟩, ⟨167, true, (116841/1000000)⟩, ⟨478, true, (139391/1000000)⟩, ⟨378, true, (93499/1000000)⟩, ⟨79, false, (110413/200000)⟩, ⟨467, true, (53777/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(4,1,8), 7, 3,6, true⟩, [69, 86, 4, 35, 46, 32, 16], ⟨367, true, (26743/200000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [69, 87, 34, 11, 68, 44, 105], ⟨237, true, (6117/62500)⟩⟩, ⟨.polynomial 40, [4, 112, 103], ⟨24, true, (347853/1000000)⟩⟩, ⟨.polynomial 41, [5, 40, 103], ⟨25, true, (3069/8000)⟩⟩, ⟨.polynomial 63, [12, 112, 103], ⟨12, true, (71179/250000)⟩⟩, ⟨.polynomial 64, [13, 110, 43], ⟨29, true, (320019/1000000)⟩⟩, ⟨.polynomial 42, [29, 116, 23], ⟨34, true, (435531/1000000)⟩⟩, ⟨.polynomial 44, [118, 112, 22], ⟨49, true, (42431/100000)⟩⟩]
def state32 : List Endpoint := [⟨49, true, (42431/100000)⟩, ⟨34, true, (435531/1000000)⟩, ⟨29, true, (320019/1000000)⟩, ⟨12, true, (71179/250000)⟩, ⟨25, true, (3069/8000)⟩, ⟨24, true, (347853/1000000)⟩, ⟨237, true, (6117/62500)⟩, ⟨367, true, (26743/200000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨49, true, (42431/100000)⟩, ⟨34, true, (435531/1000000)⟩, ⟨29, true, (320019/1000000)⟩, ⟨12, true, (71179/250000)⟩, ⟨25, true, (3069/8000)⟩, ⟨24, true, (347853/1000000)⟩, ⟨237, true, (6117/62500)⟩, ⟨367, true, (26743/200000)⟩, ⟨267, true, (136011/1000000)⟩, ⟨179, true, (100109/1000000)⟩, ⟨27, true, (161853/1000000)⟩, ⟨167, true, (116841/1000000)⟩, ⟨478, true, (139391/1000000)⟩, ⟨378, true, (93499/1000000)⟩, ⟨79, false, (110413/200000)⟩, ⟨467, true, (53777/500000)⟩, ⟨157, true, (21759/100000)⟩, ⟨679, true, (82841/500000)⟩, ⟨678, true, (52351/500000)⟩, ⟨569, true, (46983/200000)⟩, ⟨347, true, (147677/1000000)⟩, ⟨567, true, (70707/500000)⟩, ⟨13, true, (19689/50000)⟩, ⟨248, true, (1591/12500)⟩, ⟨268, true, (118641/1000000)⟩, ⟨579, true, (95537/500000)⟩, ⟨279, true, (39101/250000)⟩, ⟨127, true, (86897/500000)⟩, ⟨14, true, (195251/500000)⟩, ⟨156, false, (92177/200000)⟩, ⟨356, false, (735583/1000000)⟩, ⟨468, false, (659989/1000000)⟩, ⟨456, true, (17797/125000)⟩, ⟨246, false, (648399/1000000)⟩, ⟨459, false, (249/1000)⟩, ⟨235, true, (58211/500000)⟩, ⟨158, false, (2071288247/2520040000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨17, false, (128252943/251000000)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨38, false, (62423403/125500000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010428613/31500500000)⟩, ⟨29, false, (141943953/251000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (26908104513/55000000000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (5490071387/31500500000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 20, 21, 22, 25, 26, 27, 28, 29, 30, 32, 33, 36, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 45, [77, 73, 19], ⟨59, true, (84183/200000)⟩⟩, ⟨.polynomial 46, [77, 75, 12], ⟨17, true, (302841/1000000)⟩⟩, ⟨.polynomial 47, [76, 75, 19], ⟨79, true, (175841/500000)⟩⟩, ⟨.polynomial 48, [72, 11, 18], ⟨246, true, (67313/200000)⟩⟩, ⟨.polynomial 49, [72, 31, 20], ⟨125, true, (15137/31250)⟩⟩, ⟨.polynomial 50, [73, 13, 26], ⟨256, true, (14817/40000)⟩⟩, ⟨.polynomial 51, [74, 32, 31], ⟨259, true, (220239/500000)⟩⟩, ⟨.polynomial 52, [27, 14, 22], ⟨346, true, (194473/500000)⟩⟩]
def state33 : List Endpoint := [⟨346, true, (194473/500000)⟩, ⟨259, true, (220239/500000)⟩, ⟨256, true, (14817/40000)⟩, ⟨125, true, (15137/31250)⟩, ⟨246, true, (67313/200000)⟩, ⟨79, true, (175841/500000)⟩, ⟨17, true, (302841/1000000)⟩, ⟨59, true, (84183/200000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 53, [23, 20, 26], ⟨468, true, (351647/1000000)⟩⟩, ⟨.polynomial 65, [13, 82, 11, 86, 54], ⟨26, true, (99151/1000000)⟩⟩, ⟨.polynomial 54, [93, 5, 13, 45, 62], ⟨123, true, (4533/40000)⟩⟩, ⟨.polynomial 70, [94, 4, 13, 46, 63], ⟨239, true, (28341/250000)⟩⟩, ⟨.polynomial 66, [95, 76, 13, 84, 59], ⟨234, true, (98821/1000000)⟩⟩, ⟨.polynomial 67, [35, 75, 94, 76, 61], ⟨138, true, (48991/500000)⟩⟩, ⟨.polynomial 71, [36, 70, 89, 77, 60], ⟨139, true, (32531/250000)⟩⟩, ⟨.polynomial 55, [10, 70, 82, 71, 44], ⟨129, true, (116507/1000000)⟩⟩]
def state34 : List Endpoint := [⟨129, true, (116507/1000000)⟩, ⟨139, true, (32531/250000)⟩, ⟨138, true, (48991/500000)⟩, ⟨234, true, (98821/1000000)⟩, ⟨239, true, (28341/250000)⟩, ⟨123, true, (4533/40000)⟩, ⟨26, true, (99151/1000000)⟩, ⟨468, true, (351647/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 56, [51, 94, 84, 17, 22, 96, 69], ⟨357, true, (49557/500000)⟩⟩, ⟨.polynomial 8, [84, 16, 72, 21, 1, 94, 63], ⟨269, true, (25957/200000)⟩⟩, ⟨.polynomial 57, [89, 16, 78, 28, 13, 96, 61], ⟨57, true, (25943/200000)⟩⟩, ⟨.polynomial 10, [89, 92, 86, 19, 15, 94, 69], ⟨146, true, (205583/1000000)⟩⟩, ⟨.polynomial 11, [15, 93, 87, 19, 14, 95, 70], ⟨156, true, (41959/200000)⟩⟩, ⟨.polynomial 13, [49, 89, 19, 92, 99, 16, 73], ⟨147, true, (188437/1000000)⟩⟩, ⟨.polynomial 14, [100, 15, 19, 93, 22, 90, 74], ⟨479, true, (198449/1000000)⟩⟩, ⟨.polynomial 69, [14, 91, 47, 82, 46, 44, 56], ⟨578, true, (23803/250000)⟩⟩]
def state35 : List Endpoint := [⟨578, true, (23803/250000)⟩, ⟨479, true, (198449/1000000)⟩, ⟨147, true, (188437/1000000)⟩, ⟨156, true, (41959/200000)⟩, ⟨146, true, (205583/1000000)⟩, ⟨57, true, (25943/200000)⟩, ⟨269, true, (25957/200000)⟩, ⟨357, true, (49557/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 19, [107, 3, 59, 100, 106, 91, 76], ⟨136, true, (57679/500000)⟩⟩, ⟨.polynomial 58, [26, 79, 53, 38, 47, 37, 65], ⟨78, true, (150491/1000000)⟩⟩, ⟨.polynomial 59, [36, 7, 94], ⟨25, true, (48071/125000)⟩⟩, ⟨.polynomial 60, [17, 100, 9], ⟨29, true, (20121/62500)⟩⟩, ⟨.polynomial 22, [107, 104, 8], ⟨14, true, (391583/1000000)⟩⟩, ⟨.polynomial 25, [106, 105, 8], ⟨15, true, (79159/200000)⟩⟩, ⟨.polynomial 28, [99, 56, 7], ⟨249, true, (447853/1000000)⟩⟩, ⟨.polynomial 33, [29, 82], ⟨127, true, (87269/500000)⟩⟩]
def state36 : List Endpoint := [⟨127, true, (87269/500000)⟩, ⟨249, true, (447853/1000000)⟩, ⟨15, true, (79159/200000)⟩, ⟨14, true, (391583/1000000)⟩, ⟨29, true, (20121/62500)⟩, ⟨25, true, (48071/125000)⟩, ⟨78, true, (150491/1000000)⟩, ⟨136, true, (57679/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 35, [29, 82], ⟨279, true, (19659/125000)⟩⟩, ⟨.polynomial 36, [55, 77], ⟨37, true, (98547/500000)⟩⟩, ⟨.polynomial 61, [33, 48], ⟨579, true, (96883/500000)⟩⟩, ⟨.polynomial 68, [31, 66], ⟨268, true, (119429/1000000)⟩⟩, ⟨.polynomial 62, [27, 69], ⟨248, true, (25753/200000)⟩⟩, ⟨.polynomial 38, [7], ⟨13, true, (79159/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,6, false⟩, [91, 107, 116, 48, 115, 32, 70], ⟨567, true, (70987/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [91, 107, 20, 49, 40, 26, 104], ⟨347, true, (149993/1000000)⟩⟩]
def state37 : List Endpoint := [⟨347, true, (149993/1000000)⟩, ⟨567, true, (70987/500000)⟩, ⟨13, true, (79159/200000)⟩, ⟨248, true, (25753/200000)⟩, ⟨268, true, (119429/1000000)⟩, ⟨579, true, (96883/500000)⟩, ⟨37, true, (98547/500000)⟩, ⟨279, true, (19659/125000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 3,8, false⟩, [91, 107, 116, 30, 121, 112, 26], ⟨368, true, (94139/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,9, false⟩, [92, 108, 117, 31, 41, 10, 98], ⟨469, true, (60059/250000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,9, false⟩, [93, 109, 118, 32, 41, 35, 98], ⟨569, true, (9517/40000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,8, true⟩, [94, 110, 119, 33, 17, 109, 97], ⟨678, true, (13167/125000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [95, 111, 120, 34, 41, 11, 53], ⟨679, true, (166357/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 2,5, true⟩, [95, 27, 118, 35, 97, 86], ⟨256, false, (307351/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,1, false⟩, [95, 6, 124, 12, 16, 109, 106], ⟨157, true, (109357/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,2, false⟩, [92, 4, 120, 124, 20, 19], ⟨26, true, (49777/500000)⟩⟩]
def state38 : List Endpoint := [⟨26, true, (49777/500000)⟩, ⟨157, true, (109357/500000)⟩, ⟨256, false, (307351/500000)⟩, ⟨679, true, (166357/1000000)⟩, ⟨678, true, (13167/125000)⟩, ⟨569, true, (9517/40000)⟩, ⟨469, true, (60059/250000)⟩, ⟨368, true, (94139/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨26, true, (49777/500000)⟩, ⟨157, true, (109357/500000)⟩, ⟨256, false, (307351/500000)⟩, ⟨679, true, (166357/1000000)⟩, ⟨678, true, (13167/125000)⟩, ⟨569, true, (9517/40000)⟩, ⟨469, true, (60059/250000)⟩, ⟨368, true, (94139/1000000)⟩, ⟨347, true, (149993/1000000)⟩, ⟨567, true, (70987/500000)⟩, ⟨13, true, (79159/200000)⟩, ⟨248, true, (25753/200000)⟩, ⟨268, true, (119429/1000000)⟩, ⟨579, true, (96883/500000)⟩, ⟨37, true, (98547/500000)⟩, ⟨279, true, (19659/125000)⟩, ⟨127, true, (87269/500000)⟩, ⟨14, true, (391583/1000000)⟩, ⟨29, true, (20121/62500)⟩, ⟨136, true, (57679/500000)⟩, ⟨578, true, (23803/250000)⟩, ⟨479, true, (198449/1000000)⟩, ⟨147, true, (188437/1000000)⟩, ⟨156, true, (41959/200000)⟩, ⟨57, true, (25943/200000)⟩, ⟨269, true, (25957/200000)⟩, ⟨357, true, (49557/500000)⟩, ⟨139, true, (32531/250000)⟩, ⟨138, true, (48991/500000)⟩, ⟨239, true, (28341/250000)⟩, ⟨123, true, (4533/40000)⟩, ⟨468, true, (351647/1000000)⟩, ⟨346, true, (194473/500000)⟩, ⟨256, true, (14817/40000)⟩, ⟨24, true, (347853/1000000)⟩, ⟨367, true, (26743/200000)⟩, ⟨267, true, (136011/1000000)⟩, ⟨156, false, (92177/200000)⟩, ⟨356, false, (735583/1000000)⟩, ⟨468, false, (659989/1000000)⟩, ⟨456, true, (17797/125000)⟩, ⟨246, false, (648399/1000000)⟩, ⟨459, false, (249/1000)⟩, ⟨235, true, (58211/500000)⟩, ⟨158, false, (2071288247/2520040000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨17, false, (128252943/251000000)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨38, false, (62423403/125500000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010428613/31500500000)⟩, ⟨29, false, (141943953/251000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (26908104513/55000000000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (5490071387/31500500000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 23, 24, 25, 26, 27, 29, 30, 31, 33, 34, 36, 37, 39, 40, 42, 53, 55, 56, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(0,5,9), 6, 2,3, false⟩, [53, 5, 81, 85, 91, 43, 29], ⟨236, true, (99169/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 4,7, true⟩, [54, 6, 82, 86, 87, 68, 22], ⟨467, true, (53929/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 0,9, false⟩, [52, 3, 18, 78, 60, 55, 85], ⟨79, false, (275969/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,8, false⟩, [53, 4, 19, 79, 83, 73, 31], ⟨378, true, (5847/62500)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 4,8, true⟩, [6, 13, 40, 80, 15, 70, 35], ⟨478, true, (140391/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 1,6, false⟩, [54, 18, 20, 81, 80, 28, 68], ⟨167, true, (58697/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,2, false⟩, [53, 27, 75, 14, 97, 40, 24], ⟨27, true, (81619/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 1,9, true⟩, [45, 16, 42, 33, 34, 71, 70], ⟨179, true, (20033/200000)⟩⟩]
def state39 : List Endpoint := [⟨179, true, (20033/200000)⟩, ⟨27, true, (81619/500000)⟩, ⟨167, true, (58697/500000)⟩, ⟨478, true, (140391/1000000)⟩, ⟨378, true, (5847/62500)⟩, ⟨79, false, (275969/500000)⟩, ⟨467, true, (53929/500000)⟩, ⟨236, true, (99169/1000000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 2,6, true⟩, [54, 21, 77, 34, 7, 41, 33], ⟨267, true, (136701/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,6, true⟩, [54, 71, 4, 31, 41, 28, 16], ⟨367, true, (67253/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [54, 72, 30, 11, 53, 40, 90], ⟨237, true, (24501/250000)⟩⟩, ⟨.polynomial 40, [4, 97, 88], ⟨24, true, (174619/500000)⟩⟩, ⟨.polynomial 41, [5, 36, 88], ⟨25, true, (385953/1000000)⟩⟩, ⟨.polynomial 63, [13, 97, 88], ⟨12, true, (142777/500000)⟩⟩, ⟨.polynomial 64, [14, 95, 39], ⟨29, true, (322339/1000000)⟩⟩, ⟨.polynomial 42, [29, 101, 23], ⟨34, true, (440087/1000000)⟩⟩]
def state40 : List Endpoint := [⟨34, true, (440087/1000000)⟩, ⟨29, true, (322339/1000000)⟩, ⟨12, true, (142777/500000)⟩, ⟨25, true, (385953/1000000)⟩, ⟨24, true, (174619/500000)⟩, ⟨237, true, (24501/250000)⟩, ⟨367, true, (67253/500000)⟩, ⟨267, true, (136701/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 44, [103, 97, 22], ⟨49, true, (106559/250000)⟩⟩, ⟨.polynomial 45, [102, 98, 22], ⟨59, true, (16957/40000)⟩⟩, ⟨.polynomial 46, [102, 100, 12], ⟨17, true, (151697/500000)⟩⟩, ⟨.polynomial 47, [101, 100, 22], ⟨79, true, (352357/1000000)⟩⟩, ⟨.polynomial 48, [97, 11, 18], ⟨246, true, (337559/1000000)⟩⟩, ⟨.polynomial 49, [97, 37, 22], ⟨125, true, (121563/250000)⟩⟩, ⟨.polynomial 50, [98, 13, 31], ⟨256, true, (14867/40000)⟩⟩, ⟨.polynomial 51, [99, 38, 36], ⟨259, true, (222019/500000)⟩⟩]
def state41 : List Endpoint := [⟨259, true, (222019/500000)⟩, ⟨256, true, (14867/40000)⟩, ⟨125, true, (121563/250000)⟩, ⟨246, true, (337559/1000000)⟩, ⟨79, true, (352357/1000000)⟩, ⟨17, true, (151697/500000)⟩, ⟨59, true, (16957/40000)⟩, ⟨49, true, (106559/250000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 52, [32, 14, 22], ⟨346, true, (392357/1000000)⟩⟩, ⟨.polynomial 53, [23, 20, 29], ⟨468, true, (70717/200000)⟩⟩, ⟨.polynomial 65, [13, 107, 11, 111, 79], ⟨26, true, (49903/500000)⟩⟩, ⟨.polynomial 54, [118, 5, 13, 70, 87], ⟨123, true, (113719/1000000)⟩⟩, ⟨.polynomial 70, [119, 4, 13, 71, 88], ⟨239, true, (28559/250000)⟩⟩, ⟨.polynomial 66, [120, 101, 13, 109, 84], ⟨234, true, (12459/125000)⟩⟩, ⟨.polynomial 67, [40, 100, 119, 101, 86], ⟨138, true, (24549/250000)⟩⟩, ⟨.polynomial 71, [41, 95, 114, 102, 85], ⟨139, true, (16301/125000)⟩⟩]
def state42 : List Endpoint := [⟨139, true, (16301/125000)⟩, ⟨138, true, (24549/250000)⟩, ⟨234, true, (12459/125000)⟩, ⟨239, true, (28559/250000)⟩, ⟨123, true, (113719/1000000)⟩, ⟨26, true, (49903/500000)⟩, ⟨468, true, (70717/200000)⟩, ⟨346, true, (392357/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨139, true, (16301/125000)⟩, ⟨138, true, (24549/250000)⟩, ⟨234, true, (12459/125000)⟩, ⟨239, true, (28559/250000)⟩, ⟨123, true, (113719/1000000)⟩, ⟨26, true, (49903/500000)⟩, ⟨468, true, (70717/200000)⟩, ⟨346, true, (392357/1000000)⟩, ⟨259, true, (222019/500000)⟩, ⟨256, true, (14867/40000)⟩, ⟨125, true, (121563/250000)⟩, ⟨246, true, (337559/1000000)⟩, ⟨79, true, (352357/1000000)⟩, ⟨17, true, (151697/500000)⟩, ⟨59, true, (16957/40000)⟩, ⟨49, true, (106559/250000)⟩, ⟨34, true, (440087/1000000)⟩, ⟨25, true, (385953/1000000)⟩, ⟨24, true, (174619/500000)⟩, ⟨237, true, (24501/250000)⟩, ⟨367, true, (67253/500000)⟩, ⟨267, true, (136701/1000000)⟩, ⟨179, true, (20033/200000)⟩, ⟨27, true, (81619/500000)⟩, ⟨478, true, (140391/1000000)⟩, ⟨378, true, (5847/62500)⟩, ⟨79, false, (275969/500000)⟩, ⟨567, true, (70987/500000)⟩, ⟨13, true, (79159/200000)⟩, ⟨248, true, (25753/200000)⟩, ⟨268, true, (119429/1000000)⟩, ⟨279, true, (19659/125000)⟩, ⟨14, true, (391583/1000000)⟩, ⟨156, false, (92177/200000)⟩, ⟨356, false, (735583/1000000)⟩, ⟨468, false, (659989/1000000)⟩, ⟨456, true, (17797/125000)⟩, ⟨246, false, (648399/1000000)⟩, ⟨459, false, (249/1000)⟩, ⟨235, true, (58211/500000)⟩, ⟨158, false, (2071288247/2520040000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨17, false, (128252943/251000000)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨38, false, (62423403/125500000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010428613/31500500000)⟩, ⟨29, false, (141943953/251000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (26908104513/55000000000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (5490071387/31500500000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 41, 42, 43, 44, 47, 49, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.polynomial 55, [10, 59, 71, 60, 33], ⟨129, true, (29221/250000)⟩⟩, ⟨.polynomial 56, [40, 83, 73, 17, 20, 85, 58], ⟨357, true, (49881/500000)⟩⟩, ⟨.polynomial 8, [73, 16, 61, 19, 1, 83, 52], ⟨269, true, (130591/1000000)⟩⟩, ⟨.polynomial 57, [78, 16, 67, 26, 13, 85, 50], ⟨57, true, (13021/100000)⟩⟩, ⟨.polynomial 10, [78, 81, 75, 19, 15, 83, 58], ⟨146, true, (12879/62500)⟩⟩, ⟨.polynomial 11, [15, 82, 76, 19, 14, 84, 59], ⟨156, true, (210803/1000000)⟩⟩, ⟨.polynomial 13, [38, 78, 19, 81, 88, 16, 62], ⟨147, true, (188963/1000000)⟩⟩, ⟨.polynomial 14, [89, 15, 19, 82, 22, 79, 63], ⟨479, true, (99673/500000)⟩⟩]
def state43 : List Endpoint := [⟨479, true, (99673/500000)⟩, ⟨147, true, (188963/1000000)⟩, ⟨156, true, (210803/1000000)⟩, ⟨146, true, (12879/62500)⟩, ⟨57, true, (13021/100000)⟩, ⟨269, true, (130591/1000000)⟩, ⟨357, true, (49881/500000)⟩, ⟨129, true, (29221/250000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 69, [14, 80, 38, 71, 37, 35, 45], ⟨578, true, (48019/500000)⟩⟩, ⟨.polynomial 19, [96, 3, 48, 89, 95, 80, 65], ⟨136, true, (57747/500000)⟩⟩, ⟨.polynomial 58, [26, 68, 42, 35, 38, 34, 54], ⟨78, true, (75943/500000)⟩⟩, ⟨.polynomial 59, [34, 7, 83], ⟨25, true, (24153/62500)⟩⟩, ⟨.polynomial 60, [17, 89, 9], ⟨29, true, (323397/1000000)⟩⟩, ⟨.polynomial 22, [96, 93, 8], ⟨14, true, (6126/15625)⟩⟩, ⟨.polynomial 25, [95, 94, 8], ⟨15, true, (396803/1000000)⟩⟩, ⟨.polynomial 28, [88, 46, 7], ⟨249, true, (224809/500000)⟩⟩]
def state44 : List Endpoint := [⟨249, true, (224809/500000)⟩, ⟨15, true, (396803/1000000)⟩, ⟨14, true, (6126/15625)⟩, ⟨29, true, (323397/1000000)⟩, ⟨25, true, (24153/62500)⟩, ⟨78, true, (75943/500000)⟩, ⟨136, true, (57747/500000)⟩, ⟨578, true, (48019/500000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 33, [29, 71], ⟨127, true, (174857/1000000)⟩⟩, ⟨.polynomial 35, [29, 71], ⟨279, true, (78787/500000)⟩⟩, ⟨.polynomial 36, [46, 66], ⟨37, true, (198103/1000000)⟩⟩, ⟨.polynomial 61, [33, 45], ⟨579, true, (39041/200000)⟩⟩, ⟨.polynomial 68, [31, 55], ⟨268, true, (59891/500000)⟩⟩, ⟨.polynomial 62, [27, 58], ⟨248, true, (5179/40000)⟩⟩, ⟨.polynomial 38, [7], ⟨13, true, (396803/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,6, false⟩, [80, 96, 105, 46, 104, 32, 59], ⟨567, true, (142241/1000000)⟩⟩]
def state45 : List Endpoint := [⟨567, true, (142241/1000000)⟩, ⟨13, true, (396803/1000000)⟩, ⟨248, true, (5179/40000)⟩, ⟨268, true, (59891/500000)⟩, ⟨579, true, (39041/200000)⟩, ⟨37, true, (198103/1000000)⟩, ⟨279, true, (78787/500000)⟩, ⟨127, true, (174857/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [80, 96, 20, 47, 40, 26, 93], ⟨347, true, (18899/125000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,8, false⟩, [80, 96, 105, 30, 110, 101, 26], ⟨368, true, (23549/250000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,9, false⟩, [81, 97, 106, 31, 41, 10, 87], ⟨469, true, (60257/250000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,9, false⟩, [82, 98, 107, 32, 41, 35, 87], ⟨569, true, (47867/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,8, true⟩, [83, 99, 108, 33, 17, 98, 86], ⟨678, true, (21127/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [84, 100, 109, 34, 41, 11, 51], ⟨679, true, (83299/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 2,5, true⟩, [84, 27, 107, 35, 86, 75], ⟨256, false, (153653/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,1, false⟩, [84, 6, 113, 12, 16, 98, 95], ⟨157, true, (109647/500000)⟩⟩]
def state46 : List Endpoint := [⟨157, true, (109647/500000)⟩, ⟨256, false, (153653/250000)⟩, ⟨679, true, (83299/500000)⟩, ⟨678, true, (21127/200000)⟩, ⟨569, true, (47867/200000)⟩, ⟨469, true, (60257/250000)⟩, ⟨368, true, (23549/250000)⟩, ⟨347, true, (18899/125000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(0,5,9), 6, 0,2, false⟩, [81, 4, 109, 113, 20, 19], ⟨26, true, (4001/40000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,3, false⟩, [82, 5, 110, 114, 120, 72, 36], ⟨236, true, (24823/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 4,7, true⟩, [83, 6, 111, 115, 116, 97, 26], ⟨467, true, (21597/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 0,9, false⟩, [81, 3, 18, 107, 89, 84, 114], ⟨79, false, (551873/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,8, false⟩, [82, 4, 19, 108, 112, 102, 37], ⟨378, true, (3743/40000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 4,8, true⟩, [6, 13, 58, 109, 15, 99, 43], ⟨478, true, (140871/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 1,6, false⟩, [83, 18, 20, 110, 109, 32, 97], ⟨167, true, (29413/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,2, false⟩, [82, 31, 104, 14, 126, 57, 26], ⟨27, true, (163993/1000000)⟩⟩]
def state47 : List Endpoint := [⟨27, true, (163993/1000000)⟩, ⟨167, true, (29413/250000)⟩, ⟨478, true, (140871/1000000)⟩, ⟨378, true, (3743/40000)⟩, ⟨79, false, (551873/1000000)⟩, ⟨467, true, (21597/200000)⟩, ⟨236, true, (24823/250000)⟩, ⟨26, true, (4001/40000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨27, true, (163993/1000000)⟩, ⟨167, true, (29413/250000)⟩, ⟨478, true, (140871/1000000)⟩, ⟨378, true, (3743/40000)⟩, ⟨79, false, (551873/1000000)⟩, ⟨467, true, (21597/200000)⟩, ⟨236, true, (24823/250000)⟩, ⟨26, true, (4001/40000)⟩, ⟨157, true, (109647/500000)⟩, ⟨679, true, (83299/500000)⟩, ⟨678, true, (21127/200000)⟩, ⟨569, true, (47867/200000)⟩, ⟨469, true, (60257/250000)⟩, ⟨368, true, (23549/250000)⟩, ⟨347, true, (18899/125000)⟩, ⟨567, true, (142241/1000000)⟩, ⟨13, true, (396803/1000000)⟩, ⟨248, true, (5179/40000)⟩, ⟨268, true, (59891/500000)⟩, ⟨579, true, (39041/200000)⟩, ⟨37, true, (198103/1000000)⟩, ⟨279, true, (78787/500000)⟩, ⟨127, true, (174857/1000000)⟩, ⟨14, true, (6126/15625)⟩, ⟨136, true, (57747/500000)⟩, ⟨578, true, (48019/500000)⟩, ⟨147, true, (188963/1000000)⟩, ⟨57, true, (13021/100000)⟩, ⟨269, true, (130591/1000000)⟩, ⟨357, true, (49881/500000)⟩, ⟨139, true, (16301/125000)⟩, ⟨123, true, (113719/1000000)⟩, ⟨346, true, (392357/1000000)⟩, ⟨256, true, (14867/40000)⟩, ⟨367, true, (67253/500000)⟩, ⟨156, false, (92177/200000)⟩, ⟨356, false, (735583/1000000)⟩, ⟨468, false, (659989/1000000)⟩, ⟨456, true, (17797/125000)⟩, ⟨246, false, (648399/1000000)⟩, ⟨459, false, (249/1000)⟩, ⟨235, true, (58211/500000)⟩, ⟨158, false, (2071288247/2520040000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨17, false, (128252943/251000000)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨38, false, (62423403/125500000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010428613/31500500000)⟩, ⟨29, false, (141943953/251000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (26908104513/55000000000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (5490071387/31500500000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 26, 30, 31, 33, 36, 37, 38, 40, 44, 47, 49, 60, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 1,9, true⟩, [36, 15, 34, 29, 30, 62, 61], ⟨179, true, (100233/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,6, true⟩, [45, 20, 68, 30, 7, 34, 29], ⟨267, true, (3427/25000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,6, true⟩, [45, 62, 4, 28, 34, 26, 15], ⟨367, true, (27001/200000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [45, 63, 28, 11, 44, 34, 81], ⟨237, true, (98071/1000000)⟩⟩, ⟨.polynomial 41, [4, 31, 78], ⟨25, true, (387203/1000000)⟩⟩, ⟨.polynomial 63, [12, 87, 78], ⟨12, true, (11441/40000)⟩⟩, ⟨.polynomial 64, [13, 85, 34], ⟨29, true, (10113/31250)⟩⟩, ⟨.polynomial 42, [27, 91, 21], ⟨34, true, (88459/200000)⟩⟩]
def state48 : List Endpoint := [⟨34, true, (88459/200000)⟩, ⟨29, true, (10113/31250)⟩, ⟨12, true, (11441/40000)⟩, ⟨25, true, (387203/1000000)⟩, ⟨237, true, (98071/1000000)⟩, ⟨367, true, (27001/200000)⟩, ⟨267, true, (3427/25000)⟩, ⟨179, true, (100233/1000000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 44, [93, 87, 20], ⟨49, true, (106757/250000)⟩⟩, ⟨.polynomial 45, [92, 88, 20], ⟨59, true, (85067/200000)⟩⟩, ⟨.polynomial 46, [92, 90, 11], ⟨17, true, (75913/250000)⟩⟩, ⟨.polynomial 47, [91, 90, 20], ⟨79, true, (176299/500000)⟩⟩, ⟨.polynomial 48, [87, 10, 17], ⟨246, true, (67613/200000)⟩⟩, ⟨.polynomial 49, [87, 35, 21], ⟨125, true, (487151/1000000)⟩⟩, ⟨.polynomial 50, [88, 12, 29], ⟨256, true, (372321/1000000)⟩⟩, ⟨.polynomial 51, [89, 36, 34], ⟨259, true, (445779/1000000)⟩⟩]
def state49 : List Endpoint := [⟨259, true, (445779/1000000)⟩, ⟨256, true, (372321/1000000)⟩, ⟨125, true, (487151/1000000)⟩, ⟨246, true, (67613/200000)⟩, ⟨79, true, (176299/500000)⟩, ⟨17, true, (75913/250000)⟩, ⟨59, true, (85067/200000)⟩, ⟨49, true, (106757/250000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 52, [30, 13, 21], ⟨346, true, (197091/500000)⟩⟩, ⟨.polynomial 53, [22, 19, 27], ⟨468, true, (354491/1000000)⟩⟩, ⟨.polynomial 65, [13, 97, 11, 101, 69], ⟨26, true, (50081/500000)⟩⟩, ⟨.polynomial 54, [108, 5, 13, 60, 77], ⟨123, true, (113919/1000000)⟩⟩, ⟨.polynomial 70, [109, 4, 13, 61, 78], ⟨239, true, (57343/500000)⟩⟩, ⟨.polynomial 66, [110, 91, 13, 99, 74], ⟨234, true, (20017/200000)⟩⟩, ⟨.polynomial 67, [38, 90, 109, 91, 76], ⟨138, true, (98303/1000000)⟩⟩, ⟨.polynomial 71, [39, 85, 104, 92, 75], ⟨139, true, (2611/20000)⟩⟩]
def state50 : List Endpoint := [⟨139, true, (2611/20000)⟩, ⟨138, true, (98303/1000000)⟩, ⟨234, true, (20017/200000)⟩, ⟨239, true, (57343/500000)⟩, ⟨123, true, (113919/1000000)⟩, ⟨26, true, (50081/500000)⟩, ⟨468, true, (354491/1000000)⟩, ⟨346, true, (197091/500000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 55, [10, 85, 97, 86, 59], ⟨129, true, (58533/500000)⟩⟩, ⟨.polynomial 72, [102, 45, 90, 114, 99, 17, 79], ⟨247, true, (93111/1000000)⟩⟩, ⟨.polynomial 56, [67, 110, 100, 18, 22, 112, 85], ⟨357, true, (25019/250000)⟩⟩, ⟨.polynomial 8, [100, 17, 88, 22, 2, 110, 79], ⟨269, true, (130991/1000000)⟩⟩, ⟨.polynomial 57, [105, 17, 94, 28, 14, 112, 77], ⟨57, true, (130459/1000000)⟩⟩, ⟨.polynomial 10, [105, 108, 102, 20, 16, 110, 85], ⟨146, true, (206277/1000000)⟩⟩, ⟨.polynomial 11, [16, 109, 103, 20, 15, 111, 86], ⟨156, true, (211289/1000000)⟩⟩, ⟨.polynomial 13, [54, 105, 20, 108, 115, 17, 89], ⟨147, true, (189209/1000000)⟩⟩]
def state51 : List Endpoint := [⟨147, true, (189209/1000000)⟩, ⟨156, true, (211289/1000000)⟩, ⟨146, true, (206277/1000000)⟩, ⟨57, true, (130459/1000000)⟩, ⟨269, true, (130991/1000000)⟩, ⟨357, true, (25019/250000)⟩, ⟨247, true, (93111/1000000)⟩, ⟨129, true, (58533/500000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨147, true, (189209/1000000)⟩, ⟨156, true, (211289/1000000)⟩, ⟨146, true, (206277/1000000)⟩, ⟨57, true, (130459/1000000)⟩, ⟨269, true, (130991/1000000)⟩, ⟨357, true, (25019/250000)⟩, ⟨247, true, (93111/1000000)⟩, ⟨139, true, (2611/20000)⟩, ⟨138, true, (98303/1000000)⟩, ⟨234, true, (20017/200000)⟩, ⟨239, true, (57343/500000)⟩, ⟨123, true, (113919/1000000)⟩, ⟨26, true, (50081/500000)⟩, ⟨468, true, (354491/1000000)⟩, ⟨346, true, (197091/500000)⟩, ⟨259, true, (445779/1000000)⟩, ⟨256, true, (372321/1000000)⟩, ⟨79, true, (176299/500000)⟩, ⟨17, true, (75913/250000)⟩, ⟨59, true, (85067/200000)⟩, ⟨49, true, (106757/250000)⟩, ⟨34, true, (88459/200000)⟩, ⟨367, true, (27001/200000)⟩, ⟨267, true, (3427/25000)⟩, ⟨179, true, (100233/1000000)⟩, ⟨27, true, (163993/1000000)⟩, ⟨478, true, (140871/1000000)⟩, ⟨378, true, (3743/40000)⟩, ⟨79, false, (551873/1000000)⟩, ⟨467, true, (21597/200000)⟩, ⟨567, true, (142241/1000000)⟩, ⟨13, true, (396803/1000000)⟩, ⟨248, true, (5179/40000)⟩, ⟨268, true, (59891/500000)⟩, ⟨279, true, (78787/500000)⟩, ⟨14, true, (6126/15625)⟩, ⟨156, false, (92177/200000)⟩, ⟨356, false, (735583/1000000)⟩, ⟨468, false, (659989/1000000)⟩, ⟨456, true, (17797/125000)⟩, ⟨246, false, (648399/1000000)⟩, ⟨459, false, (249/1000)⟩, ⟨235, true, (58211/500000)⟩, ⟨158, false, (2071288247/2520040000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨17, false, (128252943/251000000)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨38, false, (62423403/125500000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010428613/31500500000)⟩, ⟨29, false, (141943953/251000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (26908104513/55000000000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (5490071387/31500500000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 22, 23, 24, 29, 30, 31, 32, 34, 35, 36, 37, 47, 48, 49, 50, 53, 55, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.polynomial 14, [84, 15, 17, 77, 20, 75, 59], ⟨479, true, (199743/1000000)⟩⟩, ⟨.polynomial 69, [14, 76, 34, 67, 33, 31, 41], ⟨578, true, (24107/250000)⟩⟩, ⟨.polynomial 19, [91, 3, 44, 84, 90, 76, 61], ⟨136, true, (2889/25000)⟩⟩, ⟨.polynomial 58, [24, 64, 38, 30, 34, 29, 50], ⟨78, true, (152561/1000000)⟩⟩, ⟨.polynomial 73, [29, 88, 10], ⟨24, true, (43763/125000)⟩⟩, ⟨.polynomial 59, [30, 8, 80], ⟨25, true, (96863/250000)⟩⟩, ⟨.polynomial 60, [18, 85, 10], ⟨29, true, (324153/1000000)⟩⟩, ⟨.polynomial 22, [92, 89, 9], ⟨14, true, (392277/1000000)⟩⟩]
def state52 : List Endpoint := [⟨14, true, (392277/1000000)⟩, ⟨29, true, (324153/1000000)⟩, ⟨25, true, (96863/250000)⟩, ⟨24, true, (43763/125000)⟩, ⟨78, true, (152561/1000000)⟩, ⟨136, true, (2889/25000)⟩, ⟨578, true, (24107/250000)⟩, ⟨479, true, (199743/1000000)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 25, [91, 90, 9], ⟨15, true, (397289/1000000)⟩⟩, ⟨.polynomial 74, [15, 32, 38], ⟨246, true, (5284/15625)⟩⟩, ⟨.polynomial 28, [16, 44, 9], ⟨249, true, (112607/250000)⟩⟩, ⟨.polynomial 33, [29, 69], ⟨127, true, (87503/500000)⟩⟩, ⟨.polynomial 35, [29, 69], ⟨279, true, (78841/500000)⟩⟩, ⟨.polynomial 36, [44, 64], ⟨37, true, (198607/1000000)⟩⟩, ⟨.polynomial 61, [33, 42], ⟨579, true, (195881/1000000)⟩⟩, ⟨.polynomial 68, [5, 53], ⟨268, true, (120001/1000000)⟩⟩]
def state53 : List Endpoint := [⟨268, true, (120001/1000000)⟩, ⟨579, true, (195881/1000000)⟩, ⟨37, true, (198607/1000000)⟩, ⟨279, true, (78841/500000)⟩, ⟨127, true, (87503/500000)⟩, ⟨249, true, (112607/250000)⟩, ⟨246, true, (5284/15625)⟩, ⟨15, true, (397289/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 62, [29, 56], ⟨248, true, (129807/1000000)⟩⟩, ⟨.polynomial 38, [8], ⟨13, true, (397289/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,6, false⟩, [78, 24, 102, 43, 101, 34, 57], ⟨567, true, (71191/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [78, 94, 22, 44, 40, 28, 91], ⟨347, true, (6071/40000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,8, false⟩, [78, 94, 102, 32, 107, 98, 28], ⟨368, true, (3769/40000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,9, false⟩, [79, 95, 103, 33, 41, 10, 85], ⟨469, true, (60343/250000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,9, false⟩, [80, 96, 104, 34, 41, 37, 85], ⟨569, true, (240011/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,8, true⟩, [81, 97, 105, 35, 19, 96, 84], ⟨678, true, (5289/50000)⟩⟩]
def state54 : List Endpoint := [⟨678, true, (5289/50000)⟩, ⟨569, true, (240011/1000000)⟩, ⟨469, true, (60343/250000)⟩, ⟨368, true, (3769/40000)⟩, ⟨347, true, (6071/40000)⟩, ⟨567, true, (71191/500000)⟩, ⟨13, true, (397289/1000000)⟩, ⟨248, true, (129807/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [82, 98, 106, 36, 41, 11, 48], ⟨679, true, (20839/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 2,5, true⟩, [82, 29, 104, 37, 84, 73], ⟨256, false, (76821/125000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,1, false⟩, [82, 6, 110, 12, 17, 96, 93], ⟨157, true, (27447/125000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,2, false⟩, [79, 4, 106, 110, 21, 20], ⟨26, true, (100273/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,3, false⟩, [80, 5, 107, 111, 117, 70, 38], ⟨236, true, (24839/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 4,7, true⟩, [81, 6, 108, 112, 113, 95, 28], ⟨467, true, (108041/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 0,9, false⟩, [79, 3, 18, 105, 87, 82, 111], ⟨79, false, (551841/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,8, false⟩, [80, 4, 19, 106, 109, 100, 39], ⟨378, true, (93587/1000000)⟩⟩]
def state55 : List Endpoint := [⟨378, true, (93587/1000000)⟩, ⟨79, false, (551841/1000000)⟩, ⟨467, true, (108041/1000000)⟩, ⟨236, true, (24839/250000)⟩, ⟨26, true, (100273/1000000)⟩, ⟨157, true, (27447/125000)⟩, ⟨256, false, (76821/125000)⟩, ⟨679, true, (20839/125000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(2,5,6), 7, 4,8, true⟩, [6, 13, 55, 107, 15, 97, 45], ⟨478, true, (141097/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 1,6, false⟩, [81, 18, 20, 108, 107, 34, 95], ⟨167, true, (11777/100000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,2, false⟩, [80, 33, 102, 14, 123, 29, 27], ⟨27, true, (20549/125000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 1,9, true⟩, [72, 16, 57, 40, 42, 98, 97], ⟨179, true, (25067/250000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,6, true⟩, [81, 21, 104, 41, 7, 52, 40], ⟨267, true, (137273/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,6, true⟩, [81, 98, 4, 37, 51, 34, 16], ⟨367, true, (135269/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [81, 99, 36, 11, 80, 49, 116], ⟨237, true, (12263/125000)⟩⟩, ⟨.polynomial 41, [4, 42, 114], ⟨25, true, (387851/1000000)⟩⟩]
def state56 : List Endpoint := [⟨25, true, (387851/1000000)⟩, ⟨237, true, (12263/125000)⟩, ⟨367, true, (135269/1000000)⟩, ⟨267, true, (137273/1000000)⟩, ⟨179, true, (25067/250000)⟩, ⟨27, true, (20549/125000)⟩, ⟨167, true, (11777/100000)⟩, ⟨478, true, (141097/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def kept57 : List Endpoint := [⟨25, true, (387851/1000000)⟩, ⟨237, true, (12263/125000)⟩, ⟨367, true, (135269/1000000)⟩, ⟨267, true, (137273/1000000)⟩, ⟨179, true, (25067/250000)⟩, ⟨27, true, (20549/125000)⟩, ⟨167, true, (11777/100000)⟩, ⟨478, true, (141097/1000000)⟩, ⟨378, true, (93587/1000000)⟩, ⟨79, false, (551841/1000000)⟩, ⟨467, true, (108041/1000000)⟩, ⟨26, true, (100273/1000000)⟩, ⟨157, true, (27447/125000)⟩, ⟨679, true, (20839/125000)⟩, ⟨678, true, (5289/50000)⟩, ⟨569, true, (240011/1000000)⟩, ⟨469, true, (60343/250000)⟩, ⟨347, true, (6071/40000)⟩, ⟨567, true, (71191/500000)⟩, ⟨13, true, (397289/1000000)⟩, ⟨248, true, (129807/1000000)⟩, ⟨268, true, (120001/1000000)⟩, ⟨579, true, (195881/1000000)⟩, ⟨37, true, (198607/1000000)⟩, ⟨279, true, (78841/500000)⟩, ⟨127, true, (87503/500000)⟩, ⟨14, true, (392277/1000000)⟩, ⟨269, true, (130991/1000000)⟩, ⟨247, true, (93111/1000000)⟩, ⟨156, false, (92177/200000)⟩, ⟨356, false, (735583/1000000)⟩, ⟨456, true, (17797/125000)⟩, ⟨246, false, (648399/1000000)⟩, ⟨459, false, (249/1000)⟩, ⟨235, true, (58211/500000)⟩, ⟨158, false, (2071288247/2520040000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨17, false, (128252943/251000000)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨38, false, (62423403/125500000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010428613/31500500000)⟩, ⟨29, false, (141943953/251000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (26908104513/55000000000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (5490071387/31500500000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked57 : references state56 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 32, 44, 46, 76, 77, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept57 := by decide +kernel

def steps57 : List Step := [⟨.polynomial 63, [11, 73, 65], ⟨12, true, (286273/1000000)⟩⟩, ⟨.polynomial 64, [12, 71, 28], ⟨29, true, (40533/125000)⟩⟩, ⟨.polynomial 42, [25, 77, 19], ⟨34, true, (221691/500000)⟩⟩, ⟨.polynomial 44, [79, 73, 19], ⟨49, true, (106843/250000)⟩⟩, ⟨.polynomial 45, [78, 74, 19], ⟨59, true, (426011/1000000)⟩⟩, ⟨.polynomial 46, [78, 76, 11], ⟨17, true, (30377/100000)⟩⟩, ⟨.polynomial 47, [77, 76, 19], ⟨79, true, (44089/125000)⟩⟩, ⟨.polynomial 48, [35, 10, 17], ⟨246, true, (13537/40000)⟩⟩]
def state57 : List Endpoint := [⟨246, true, (13537/40000)⟩, ⟨79, true, (44089/125000)⟩, ⟨17, true, (30377/100000)⟩, ⟨59, true, (426011/1000000)⟩, ⟨49, true, (106843/250000)⟩, ⟨34, true, (221691/500000)⟩, ⟨29, true, (40533/125000)⟩, ⟨12, true, (286273/1000000)⟩] ++ kept57
theorem checked57 : replayWithCorners facts clauses kept57 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 49, [74, 33, 20], ⟨125, true, (243791/500000)⟩⟩, ⟨.polynomial 50, [75, 12, 27], ⟨256, true, (74531/200000)⟩⟩, ⟨.polynomial 51, [76, 34, 32], ⟨259, true, (446563/1000000)⟩⟩, ⟨.polynomial 53, [21, 18, 25], ⟨468, true, (177459/500000)⟩⟩, ⟨.polynomial 65, [12, 82, 10, 86, 55], ⟨26, true, (20069/200000)⟩⟩, ⟨.polynomial 54, [93, 4, 12, 47, 63], ⟨123, true, (114019/1000000)⟩⟩, ⟨.polynomial 70, [94, 3, 12, 48, 64], ⟨239, true, (114901/1000000)⟩⟩, ⟨.polynomial 66, [95, 77, 12, 84, 60], ⟨234, true, (100289/1000000)⟩⟩]
def state58 : List Endpoint := [⟨234, true, (100289/1000000)⟩, ⟨239, true, (114901/1000000)⟩, ⟨123, true, (114019/1000000)⟩, ⟨26, true, (20069/200000)⟩, ⟨468, true, (177459/500000)⟩, ⟨259, true, (446563/1000000)⟩, ⟨256, true, (74531/200000)⟩, ⟨125, true, (243791/500000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 67, [35, 76, 94, 77, 62], ⟨138, true, (49177/500000)⟩⟩, ⟨.polynomial 71, [36, 71, 89, 78, 61], ⟨139, true, (130619/1000000)⟩⟩, ⟨.polynomial 55, [9, 71, 83, 72, 47], ⟨129, true, (117153/1000000)⟩⟩, ⟨.polynomial 72, [87, 42, 76, 99, 85, 16, 65], ⟨247, true, (93319/1000000)⟩⟩, ⟨.polynomial 56, [54, 95, 86, 17, 21, 97, 71], ⟨357, true, (100231/1000000)⟩⟩, ⟨.polynomial 8, [86, 16, 74, 21, 2, 95, 65], ⟨269, true, (13119/100000)⟩⟩, ⟨.polynomial 57, [90, 16, 80, 27, 13, 97, 63], ⟨57, true, (130583/1000000)⟩⟩, ⟨.polynomial 10, [90, 93, 88, 19, 15, 95, 71], ⟨146, true, (206393/1000000)⟩⟩]
def state59 : List Endpoint := [⟨146, true, (206393/1000000)⟩, ⟨57, true, (130583/1000000)⟩, ⟨269, true, (13119/100000)⟩, ⟨357, true, (100231/1000000)⟩, ⟨247, true, (93319/1000000)⟩, ⟨129, true, (117153/1000000)⟩, ⟨139, true, (130619/1000000)⟩, ⟨138, true, (49177/500000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 11, [15, 94, 89, 19, 14, 96, 72], ⟨156, true, (105763/500000)⟩⟩, ⟨.polynomial 14, [100, 14, 18, 93, 21, 91, 75], ⟨479, true, (99961/500000)⟩⟩, ⟨.polynomial 69, [14, 92, 47, 83, 46, 44, 58], ⟨578, true, (48311/500000)⟩⟩, ⟨.polynomial 58, [24, 79, 53, 35, 46, 34, 65], ⟨78, true, (30577/200000)⟩⟩, ⟨.polynomial 73, [33, 103, 8], ⟨24, true, (350711/1000000)⟩⟩, ⟨.polynomial 59, [34, 6, 95], ⟨25, true, (15519/40000)⟩⟩, ⟨.polynomial 60, [17, 100, 8], ⟨29, true, (64907/200000)⟩⟩, ⟨.polynomial 22, [107, 104, 7], ⟨14, true, (392393/1000000)⟩⟩]
def state60 : List Endpoint := [⟨14, true, (392393/1000000)⟩, ⟨29, true, (64907/200000)⟩, ⟨25, true, (15519/40000)⟩, ⟨24, true, (350711/1000000)⟩, ⟨78, true, (30577/200000)⟩, ⟨578, true, (48311/500000)⟩, ⟨479, true, (99961/500000)⟩, ⟨156, true, (105763/500000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 25, [106, 105, 7], ⟨15, true, (198763/500000)⟩⟩, ⟨.polynomial 28, [13, 57, 7], ⟨249, true, (450923/1000000)⟩⟩, ⟨.polynomial 33, [28, 83], ⟨127, true, (87537/500000)⟩⟩, ⟨.polynomial 35, [28, 83], ⟨279, true, (157733/1000000)⟩⟩, ⟨.polynomial 36, [55, 78], ⟨37, true, (198851/1000000)⟩⟩, ⟨.polynomial 61, [32, 46], ⟨579, true, (98103/500000)⟩⟩, ⟨.polynomial 62, [26, 70], ⟨248, true, (129963/1000000)⟩⟩, ⟨.polynomial 38, [6], ⟨13, true, (198763/500000)⟩⟩]
def state61 : List Endpoint := [⟨13, true, (198763/500000)⟩, ⟨248, true, (129963/1000000)⟩, ⟨579, true, (98103/500000)⟩, ⟨37, true, (198851/1000000)⟩, ⟨279, true, (157733/1000000)⟩, ⟨127, true, (87537/500000)⟩, ⟨249, true, (450923/1000000)⟩, ⟨15, true, (198763/500000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨13, true, (198763/500000)⟩, ⟨248, true, (129963/1000000)⟩, ⟨579, true, (98103/500000)⟩, ⟨37, true, (198851/1000000)⟩, ⟨279, true, (157733/1000000)⟩, ⟨127, true, (87537/500000)⟩, ⟨249, true, (450923/1000000)⟩, ⟨15, true, (198763/500000)⟩, ⟨14, true, (392393/1000000)⟩, ⟨29, true, (64907/200000)⟩, ⟨25, true, (15519/40000)⟩, ⟨24, true, (350711/1000000)⟩, ⟨78, true, (30577/200000)⟩, ⟨578, true, (48311/500000)⟩, ⟨479, true, (99961/500000)⟩, ⟨156, true, (105763/500000)⟩, ⟨57, true, (130583/1000000)⟩, ⟨269, true, (13119/100000)⟩, ⟨357, true, (100231/1000000)⟩, ⟨247, true, (93319/1000000)⟩, ⟨139, true, (130619/1000000)⟩, ⟨138, true, (49177/500000)⟩, ⟨234, true, (100289/1000000)⟩, ⟨239, true, (114901/1000000)⟩, ⟨123, true, (114019/1000000)⟩, ⟨26, true, (20069/200000)⟩, ⟨468, true, (177459/500000)⟩, ⟨259, true, (446563/1000000)⟩, ⟨256, true, (74531/200000)⟩, ⟨79, true, (44089/125000)⟩, ⟨59, true, (426011/1000000)⟩, ⟨49, true, (106843/250000)⟩, ⟨34, true, (221691/500000)⟩, ⟨367, true, (135269/1000000)⟩, ⟨267, true, (137273/1000000)⟩, ⟨179, true, (25067/250000)⟩, ⟨27, true, (20549/125000)⟩, ⟨156, false, (92177/200000)⟩, ⟨356, false, (735583/1000000)⟩, ⟨456, true, (17797/125000)⟩, ⟨246, false, (648399/1000000)⟩, ⟨459, false, (249/1000)⟩, ⟨235, true, (58211/500000)⟩, ⟨158, false, (2071288247/2520040000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨17, false, (128252943/251000000)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨38, false, (62423403/125500000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010428613/31500500000)⟩, ⟨29, false, (141943953/251000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (26908104513/55000000000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (5490071387/31500500000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 33, 35, 36, 37, 42, 43, 44, 45, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(0,2,4), 7, 5,6, false⟩, [59, 19, 83, 36, 82, 28, 39], ⟨567, true, (17807/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [59, 75, 17, 37, 33, 23, 72], ⟨347, true, (152063/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,9, false⟩, [59, 75, 83, 27, 33, 8, 65], ⟨469, true, (15097/62500)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,9, false⟩, [60, 76, 84, 28, 33, 30, 65], ⟨569, true, (60081/250000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,8, true⟩, [61, 77, 85, 29, 16, 76, 64], ⟨678, true, (2117/20000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [62, 78, 86, 30, 34, 9, 40], ⟨679, true, (10423/62500)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 2,5, true⟩, [62, 23, 84, 31, 64, 53], ⟨256, false, (307273/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,1, false⟩, [62, 5, 90, 10, 14, 76, 73], ⟨157, true, (43943/200000)⟩⟩]
def state62 : List Endpoint := [⟨157, true, (43943/200000)⟩, ⟨256, false, (307273/500000)⟩, ⟨679, true, (10423/62500)⟩, ⟨678, true, (2117/20000)⟩, ⟨569, true, (60081/250000)⟩, ⟨469, true, (15097/62500)⟩, ⟨347, true, (152063/1000000)⟩, ⟨567, true, (17807/125000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(0,5,9), 6, 0,2, false⟩, [59, 4, 86, 90, 18, 17], ⟨26, true, (251/2500)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,3, false⟩, [60, 5, 87, 91, 97, 51, 32], ⟨236, true, (49693/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 4,7, true⟩, [61, 6, 88, 92, 93, 75, 24], ⟨467, true, (54033/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 0,9, false⟩, [59, 3, 16, 85, 67, 62, 91], ⟨79, false, (22073/40000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,8, false⟩, [60, 4, 17, 86, 89, 80, 33], ⟨378, true, (93593/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 4,8, true⟩, [6, 12, 47, 87, 14, 77, 39], ⟨478, true, (35301/250000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 1,6, false⟩, [61, 16, 18, 88, 87, 29, 75], ⟨167, true, (29457/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,2, false⟩, [60, 29, 82, 13, 103, 26, 24], ⟨27, true, (164611/1000000)⟩⟩]
def state63 : List Endpoint := [⟨27, true, (164611/1000000)⟩, ⟨167, true, (29457/250000)⟩, ⟨478, true, (35301/250000)⟩, ⟨378, true, (93593/1000000)⟩, ⟨79, false, (22073/40000)⟩, ⟨467, true, (54033/500000)⟩, ⟨236, true, (49693/500000)⟩, ⟨26, true, (251/2500)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 1,9, true⟩, [54, 15, 49, 34, 36, 78, 77], ⟨179, true, (20057/200000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,6, true⟩, [61, 19, 84, 35, 7, 45, 34], ⟨267, true, (13737/100000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [61, 78, 31, 10, 60, 42, 95], ⟨237, true, (98121/1000000)⟩⟩, ⟨.polynomial 41, [3, 35, 93], ⟨25, true, (194097/500000)⟩⟩, ⟨.polynomial 64, [11, 98, 37], ⟨29, true, (32459/100000)⟩⟩, ⟨.polynomial 42, [24, 104, 19], ⟨34, true, (221957/500000)⟩⟩, ⟨.polynomial 44, [106, 100, 19], ⟨49, true, (13361/31250)⟩⟩, ⟨.polynomial 45, [105, 101, 19], ⟨59, true, (106581/250000)⟩⟩]
def state64 : List Endpoint := [⟨59, true, (106581/250000)⟩, ⟨49, true, (13361/31250)⟩, ⟨34, true, (221957/500000)⟩, ⟨29, true, (32459/100000)⟩, ⟨25, true, (194097/500000)⟩, ⟨237, true, (98121/1000000)⟩, ⟨267, true, (13737/100000)⟩, ⟨179, true, (20057/200000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def kept65 : List Endpoint := [⟨59, true, (106581/250000)⟩, ⟨49, true, (13361/31250)⟩, ⟨34, true, (221957/500000)⟩, ⟨29, true, (32459/100000)⟩, ⟨25, true, (194097/500000)⟩, ⟨237, true, (98121/1000000)⟩, ⟨267, true, (13737/100000)⟩, ⟨179, true, (20057/200000)⟩, ⟨27, true, (164611/1000000)⟩, ⟨167, true, (29457/250000)⟩, ⟨478, true, (35301/250000)⟩, ⟨378, true, (93593/1000000)⟩, ⟨79, false, (22073/40000)⟩, ⟨467, true, (54033/500000)⟩, ⟨157, true, (43943/200000)⟩, ⟨679, true, (10423/62500)⟩, ⟨678, true, (2117/20000)⟩, ⟨567, true, (17807/125000)⟩, ⟨13, true, (198763/500000)⟩, ⟨579, true, (98103/500000)⟩, ⟨37, true, (198851/1000000)⟩, ⟨279, true, (157733/1000000)⟩, ⟨127, true, (87537/500000)⟩, ⟨14, true, (392393/1000000)⟩, ⟨247, true, (93319/1000000)⟩, ⟨156, false, (92177/200000)⟩, ⟨456, true, (17797/125000)⟩, ⟨246, false, (648399/1000000)⟩, ⟨459, false, (249/1000)⟩, ⟨235, true, (58211/500000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨17, false, (128252943/251000000)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨38, false, (62423403/125500000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010428613/31500500000)⟩, ⟨29, false, (141943953/251000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (26908104513/55000000000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (5490071387/31500500000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked65 : references state64 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 18, 19, 23, 24, 26, 27, 28, 29, 32, 43, 61, 63, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept65 := by decide +kernel

def steps65 : List Step := [⟨.polynomial 46, [67, 65, 9], ⟨17, true, (75957/250000)⟩⟩, ⟨.polynomial 47, [66, 65, 16], ⟨79, true, (5512/15625)⟩⟩, ⟨.polynomial 48, [26, 8, 15], ⟨246, true, (67751/200000)⟩⟩, ⟨.polynomial 49, [63, 25, 17], ⟨125, true, (487789/1000000)⟩⟩, ⟨.polynomial 50, [64, 10, 21], ⟨256, true, (186413/500000)⟩⟩, ⟨.polynomial 51, [65, 26, 24], ⟨259, true, (446939/1000000)⟩⟩, ⟨.polynomial 53, [19, 16, 22], ⟨468, true, (4439/12500)⟩⟩, ⟨.polynomial 65, [11, 71, 10, 75, 44], ⟨26, true, (100439/1000000)⟩⟩]
def state65 : List Endpoint := [⟨26, true, (100439/1000000)⟩, ⟨468, true, (4439/12500)⟩, ⟨259, true, (446939/1000000)⟩, ⟨256, true, (186413/500000)⟩, ⟨125, true, (487789/1000000)⟩, ⟨246, true, (67751/200000)⟩, ⟨79, true, (5512/15625)⟩, ⟨17, true, (75957/250000)⟩] ++ kept65
theorem checked65 : replayWithCorners facts clauses kept65 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 70, [82, 2, 11, 37, 52], ⟨239, true, (57503/500000)⟩⟩, ⟨.polynomial 66, [83, 65, 11, 72, 48], ⟨234, true, (25097/250000)⟩⟩, ⟨.polynomial 67, [28, 64, 82, 65, 50], ⟨138, true, (98379/1000000)⟩⟩, ⟨.polynomial 55, [7, 58, 70, 59, 36], ⟨129, true, (58597/500000)⟩⟩, ⟨.polynomial 72, [74, 32, 63, 86, 72, 14, 52], ⟨247, true, (4671/50000)⟩⟩, ⟨.polynomial 56, [42, 82, 73, 15, 18, 84, 58], ⟨357, true, (100307/1000000)⟩⟩, ⟨.polynomial 8, [73, 14, 61, 18, 2, 82, 52], ⟨269, true, (16411/125000)⟩⟩, ⟨.polynomial 57, [77, 14, 67, 23, 11, 84, 50], ⟨57, true, (65323/500000)⟩⟩]
def state66 : List Endpoint := [⟨57, true, (65323/500000)⟩, ⟨269, true, (16411/125000)⟩, ⟨357, true, (100307/1000000)⟩, ⟨247, true, (4671/50000)⟩, ⟨129, true, (58597/500000)⟩, ⟨138, true, (98379/1000000)⟩, ⟨234, true, (25097/250000)⟩, ⟨239, true, (57503/500000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 10, [77, 80, 75, 17, 13, 82, 58], ⟨146, true, (206477/1000000)⟩⟩, ⟨.polynomial 11, [13, 81, 76, 17, 12, 83, 59], ⟨156, true, (211639/1000000)⟩⟩, ⟨.polynomial 14, [87, 12, 16, 80, 19, 78, 62], ⟨479, true, (20001/100000)⟩⟩, ⟨.polynomial 58, [21, 65, 42, 30, 37, 29, 51], ⟨78, true, (153043/1000000)⟩⟩, ⟨.polynomial 73, [28, 89, 7], ⟨24, true, (351031/1000000)⟩⟩, ⟨.polynomial 59, [29, 5, 81], ⟨25, true, (388257/1000000)⟩⟩, ⟨.polynomial 60, [14, 86, 7], ⟨29, true, (324727/1000000)⟩⟩, ⟨.polynomial 22, [93, 90, 6], ⟨14, true, (392477/1000000)⟩⟩]
def state67 : List Endpoint := [⟨14, true, (392477/1000000)⟩, ⟨29, true, (324727/1000000)⟩, ⟨25, true, (388257/1000000)⟩, ⟨24, true, (351031/1000000)⟩, ⟨78, true, (153043/1000000)⟩, ⟨479, true, (20001/100000)⟩, ⟨156, true, (211639/1000000)⟩, ⟨146, true, (206477/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 25, [92, 91, 6], ⟨15, true, (397639/1000000)⟩⟩, ⟨.polynomial 28, [12, 46, 6], ⟨249, true, (451163/1000000)⟩⟩, ⟨.polynomial 33, [25, 69], ⟨127, true, (175107/1000000)⟩⟩, ⟨.polynomial 35, [25, 69], ⟨279, true, (78879/500000)⟩⟩, ⟨.polynomial 36, [46, 64], ⟨37, true, (198969/1000000)⟩⟩, ⟨.polynomial 61, [29, 41], ⟨579, true, (49089/250000)⟩⟩, ⟨.polynomial 62, [23, 57], ⟨248, true, (130037/1000000)⟩⟩, ⟨.polynomial 38, [6], ⟨13, true, (397639/1000000)⟩⟩]
def state68 : List Endpoint := [⟨13, true, (397639/1000000)⟩, ⟨248, true, (130037/1000000)⟩, ⟨579, true, (49089/250000)⟩, ⟨37, true, (198969/1000000)⟩, ⟨279, true, (78879/500000)⟩, ⟨127, true, (175107/1000000)⟩, ⟨249, true, (451163/1000000)⟩, ⟨15, true, (397639/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def kept69 : List Endpoint := [⟨13, true, (397639/1000000)⟩, ⟨248, true, (130037/1000000)⟩, ⟨579, true, (49089/250000)⟩, ⟨37, true, (198969/1000000)⟩, ⟨279, true, (78879/500000)⟩, ⟨127, true, (175107/1000000)⟩, ⟨249, true, (451163/1000000)⟩, ⟨15, true, (397639/1000000)⟩, ⟨14, true, (392477/1000000)⟩, ⟨29, true, (324727/1000000)⟩, ⟨25, true, (388257/1000000)⟩, ⟨24, true, (351031/1000000)⟩, ⟨78, true, (153043/1000000)⟩, ⟨479, true, (20001/100000)⟩, ⟨156, true, (211639/1000000)⟩, ⟨57, true, (65323/500000)⟩, ⟨269, true, (16411/125000)⟩, ⟨357, true, (100307/1000000)⟩, ⟨247, true, (4671/50000)⟩, ⟨138, true, (98379/1000000)⟩, ⟨234, true, (25097/250000)⟩, ⟨239, true, (57503/500000)⟩, ⟨26, true, (100439/1000000)⟩, ⟨468, true, (4439/12500)⟩, ⟨259, true, (446939/1000000)⟩, ⟨256, true, (186413/500000)⟩, ⟨79, true, (5512/15625)⟩, ⟨59, true, (106581/250000)⟩, ⟨49, true, (13361/31250)⟩, ⟨34, true, (221957/500000)⟩, ⟨267, true, (13737/100000)⟩, ⟨179, true, (20057/200000)⟩, ⟨27, true, (164611/1000000)⟩, ⟨156, false, (92177/200000)⟩, ⟨456, true, (17797/125000)⟩, ⟨459, false, (249/1000)⟩, ⟨235, true, (58211/500000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨34, false, (26010428613/31500500000)⟩, ⟨29, false, (141943953/251000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked69 : references state68 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 30, 32, 33, 34, 38, 39, 40, 57, 58, 60, 61, 62, 63, 64, 65, 66, 69, 70, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 105, 106] = some kept69 := by decide +kernel

def steps69 : List Step := [⟨.barycentric ⟨(0,2,4), 7, 5,6, false⟩, [48, 18, 71, 32, 70, 25, 34], ⟨567, true, (28499/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [48, 64, 16, 33, 30, 21, 61], ⟨347, true, (38051/250000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,9, false⟩, [48, 64, 71, 24, 30, 8, 54], ⟨469, true, (120821/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,9, false⟩, [49, 65, 72, 25, 30, 27, 54], ⟨569, true, (30059/125000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,8, true⟩, [50, 66, 73, 26, 16, 65, 53], ⟨678, true, (105883/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [51, 67, 74, 27, 31, 9, 36], ⟨679, true, (33359/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 2,5, true⟩, [51, 22, 72, 28, 53, 46], ⟨256, false, (122907/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,1, false⟩, [51, 5, 78, 10, 14, 65, 62], ⟨157, true, (219783/1000000)⟩⟩]
def state69 : List Endpoint := [⟨157, true, (219783/1000000)⟩, ⟨256, false, (122907/200000)⟩, ⟨679, true, (33359/200000)⟩, ⟨678, true, (105883/1000000)⟩, ⟨569, true, (30059/125000)⟩, ⟨469, true, (120821/500000)⟩, ⟨347, true, (38051/250000)⟩, ⟨567, true, (28499/200000)⟩] ++ kept69
theorem checked69 : replayWithCorners facts clauses kept69 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(0,5,9), 6, 0,2, false⟩, [50, 4, 74, 78, 18, 17], ⟨26, true, (100467/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,3, false⟩, [51, 5, 75, 79, 83, 45, 30], ⟨236, true, (99401/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 4,7, true⟩, [52, 6, 76, 80, 81, 64, 23], ⟨467, true, (54039/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,8, false⟩, [52, 3, 16, 74, 76, 68, 30], ⟨378, true, (23399/250000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 4,8, true⟩, [5, 11, 42, 75, 13, 65, 35], ⟨478, true, (28251/200000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 1,6, false⟩, [53, 15, 17, 76, 75, 27, 63], ⟨167, true, (23571/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,2, false⟩, [52, 27, 70, 12, 88, 25, 23], ⟨27, true, (82361/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,6, true⟩, [52, 17, 71, 32, 5, 40, 31], ⟨267, true, (68709/500000)⟩⟩]
def state70 : List Endpoint := [⟨267, true, (68709/500000)⟩, ⟨27, true, (82361/500000)⟩, ⟨167, true, (23571/200000)⟩, ⟨478, true, (28251/200000)⟩, ⟨378, true, (23399/250000)⟩, ⟨467, true, (54039/500000)⟩, ⟨236, true, (99401/1000000)⟩, ⟨26, true, (100467/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def kept71 : List Endpoint := [⟨267, true, (68709/500000)⟩, ⟨27, true, (82361/500000)⟩, ⟨167, true, (23571/200000)⟩, ⟨478, true, (28251/200000)⟩, ⟨378, true, (23399/250000)⟩, ⟨467, true, (54039/500000)⟩, ⟨26, true, (100467/1000000)⟩, ⟨157, true, (219783/1000000)⟩, ⟨679, true, (33359/200000)⟩, ⟨678, true, (105883/1000000)⟩, ⟨569, true, (30059/125000)⟩, ⟨469, true, (120821/500000)⟩, ⟨347, true, (38051/250000)⟩, ⟨567, true, (28499/200000)⟩, ⟨13, true, (397639/1000000)⟩, ⟨579, true, (49089/250000)⟩, ⟨37, true, (198969/1000000)⟩, ⟨279, true, (78879/500000)⟩, ⟨127, true, (175107/1000000)⟩, ⟨14, true, (392477/1000000)⟩, ⟨57, true, (65323/500000)⟩, ⟨269, true, (16411/125000)⟩, ⟨156, false, (92177/200000)⟩, ⟨459, false, (249/1000)⟩, ⟨235, true, (58211/500000)⟩, ⟨134, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨29, false, (141943953/251000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked71 : references state70 [0, 1, 2, 3, 4, 5, 7, 8, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 24, 31, 32, 49, 51, 52, 55, 58, 59, 61, 62, 63, 65, 66, 67, 70, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90] = some kept71 := by decide +kernel

def steps71 : List Step := [⟨.polynomial 41, [1, 20, 38], ⟨25, true, (24273/62500)⟩⟩, ⟨.polynomial 64, [7, 42, 22], ⟨29, true, (64951/200000)⟩⟩, ⟨.polynomial 42, [18, 48, 14], ⟨34, true, (444173/1000000)⟩⟩, ⟨.polynomial 44, [50, 44, 14], ⟨49, true, (213821/500000)⟩⟩, ⟨.polynomial 45, [49, 45, 14], ⟨59, true, (53309/125000)⟩⟩, ⟨.polynomial 46, [49, 47, 7], ⟨17, true, (60771/200000)⟩⟩, ⟨.polynomial 47, [48, 47, 14], ⟨79, true, (70559/200000)⟩⟩, ⟨.polynomial 49, [45, 25, 14], ⟨125, true, (48789/100000)⟩⟩]
def state71 : List Endpoint := [⟨125, true, (48789/100000)⟩, ⟨79, true, (70559/200000)⟩, ⟨17, true, (60771/200000)⟩, ⟨59, true, (53309/125000)⟩, ⟨49, true, (213821/500000)⟩, ⟨34, true, (444173/1000000)⟩, ⟨29, true, (64951/200000)⟩, ⟨25, true, (24273/62500)⟩] ++ kept71
theorem checked71 : replayWithCorners facts clauses kept71 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 50, [46, 8, 21], ⟨256, true, (372913/1000000)⟩⟩, ⟨.polynomial 51, [47, 26, 24], ⟨259, true, (223557/500000)⟩⟩, ⟨.polynomial 53, [15, 13, 19], ⟨468, true, (22201/62500)⟩⟩, ⟨.polynomial 65, [10, 52, 9, 56, 37], ⟨26, true, (100487/1000000)⟩⟩, ⟨.polynomial 55, [4, 44, 49, 45, 34], ⟨129, true, (23443/200000)⟩⟩, ⟨.polynomial 8, [50, 8, 45, 12, 0, 58, 40], ⟨269, true, (131337/1000000)⟩⟩, ⟨.polynomial 11, [6, 55, 51, 9, 5, 57, 42], ⟨156, true, (42339/200000)⟩⟩, ⟨.polynomial 13, [34, 53, 9, 54, 61, 7, 45], ⟨147, true, (47353/250000)⟩⟩]
def state72 : List Endpoint := [⟨147, true, (47353/250000)⟩, ⟨156, true, (42339/200000)⟩, ⟨269, true, (131337/1000000)⟩, ⟨129, true, (23443/200000)⟩, ⟨26, true, (100487/1000000)⟩, ⟨468, true, (22201/62500)⟩, ⟨259, true, (223557/500000)⟩, ⟨256, true, (372913/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 14, [62, 6, 9, 55, 12, 54, 46], ⟨479, true, (50013/250000)⟩⟩, ⟨.polynomial 19, [66, 2, 41, 61, 65, 54, 47], ⟨136, true, (57807/500000)⟩⟩, ⟨.polynomial 58, [15, 49, 37, 22, 32, 21, 43], ⟨78, true, (76561/500000)⟩⟩, ⟨.polynomial 75, [7, 63, 56], ⟨12, true, (286487/1000000)⟩⟩, ⟨.polynomial 60, [8, 61, 6], ⟨29, true, (40603/125000)⟩⟩, ⟨.polynomial 24, [67, 2, 24], ⟨48, true, (387377/1000000)⟩⟩, ⟨.polynomial 76, [6, 25, 53], ⟨148, true, (423667/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,9, false⟩, [52, 60, 67, 11, 18, 13, 56], ⟨569, true, (240541/1000000)⟩⟩]
def state73 : List Endpoint := [⟨569, true, (240541/1000000)⟩, ⟨148, true, (423667/1000000)⟩, ⟨48, true, (387377/1000000)⟩, ⟨29, true, (40603/125000)⟩, ⟨12, true, (286487/1000000)⟩, ⟨78, true, (76561/500000)⟩, ⟨136, true, (57807/500000)⟩, ⟨479, true, (50013/250000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def kept74 : List Endpoint := [⟨569, true, (240541/1000000)⟩, ⟨148, true, (423667/1000000)⟩, ⟨48, true, (387377/1000000)⟩, ⟨29, true, (40603/125000)⟩, ⟨12, true, (286487/1000000)⟩, ⟨78, true, (76561/500000)⟩, ⟨136, true, (57807/500000)⟩, ⟨479, true, (50013/250000)⟩, ⟨26, true, (100487/1000000)⟩, ⟨468, true, (22201/62500)⟩, ⟨79, true, (70559/200000)⟩, ⟨17, true, (60771/200000)⟩, ⟨59, true, (53309/125000)⟩, ⟨34, true, (444173/1000000)⟩, ⟨459, false, (249/1000)⟩, ⟨59, false, (41580/63001)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked74 : references state73 [0, 1, 2, 3, 4, 5, 6, 7, 12, 13, 17, 18, 19, 21, 47, 50, 53, 55, 57, 58, 59, 60, 61, 62, 64, 65, 66, 67, 68, 69, 70, 73] = some kept74 := by decide +kernel

def steps74 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 7,8, true⟩, [16, 22, 28, 8, 5, 21, 17], ⟨678, true, (1059/10000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 4,7, true⟩, [16, 1, 26, 30, 31, 20, 8], ⟨467, true, (27021/250000)⟩⟩]
def state74 : List Endpoint := [⟨467, true, (27021/250000)⟩, ⟨678, true, (1059/10000)⟩] ++ kept74
theorem checked74 : replayWithCorners facts clauses kept74 steps74 = some state74 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12]), ((-40603/125000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-286487/1000000),[])]
def factor2 : Polynomial := [(1,[2, 3]), (-1,[0, 2]), (1,[0]), ((-444173/1000000),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-387377/1000000),[])]
def factor4 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-53309/125000),[])]
def factor5 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor6 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor7 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-423667/1000000),[])]
def factor8 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-22201/62500),[])]
def factor10 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-57807/500000),[])]
def factor11 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-60771/200000),[])]
def factor12 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-76561/500000),[])]
def factor13 : Polynomial := [(-1,[8, 11]), (1,[7, 8]), (1,[6, 11]), (1,[9, 10]), (-1,[6, 9]), (-1,[7, 10]), ((-1059/10000),[])]
def factor14 : Polynomial := [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1]), ((-93/1000),[])]
def factor17 : Polynomial := [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5]), ((-93/1000),[])]
def factor18 : Polynomial := [(-1,[8, 11]), (1,[5, 8]), (1,[9, 10]), (-1,[5, 10]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[8, 13]), (-1,[0, 8]), (-1,[9, 12]), (1,[0, 12]), ((-70559/200000),[])]
def factor20 : Polynomial := [(1,[2]),(-1,[4])]
def factor21 : Polynomial := [(1,[3, 10]), (-1,[1, 3]), ((-93/250),[])]
def factor22 : Polynomial := [(1,[3, 10]), (-1,[1, 3]), ((-93/250),[]), (-1,[11]), (1,[10, 11])]
def factor23 : Polynomial := [(1,[13]), ((-211/250),[])]
def factor24 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[4]),(-1,[3])]
def factor32 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
def factor33 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor35 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor36 : Polynomial := [(-1,[6, 9]), (1,[0, 6]), (1,[7, 8]), (-1,[0, 8]), ((-93/1000),[])]
def factor37 : Polynomial := [(1,[6, 9]), (-1,[3, 6]), (-1,[9]), (-1,[7, 8]), (1,[7]), (1,[3, 8]), ((-27021/250000),[])]
def factor38 : Polynomial := [(1,[4, 7]), (-1,[0, 4]), (-1,[6]), (1,[0, 6]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state74, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨29, true, (40603/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)
    change (((40603/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,9)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (286487/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((286487/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨34, true, (444173/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,4) true hs (by decide) (by decide +kernel)
    change (((444173/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,4)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (387377/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((387377/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (53309/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((53309/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨148, true, (423667/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((423667/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (22201/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((22201/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (57807/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((57807/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (60771/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((60771/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (76561/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((76561/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨678, true, (1059/10000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) false hs (by decide) (by decide +kernel)
    change (((1059/10000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨69, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨178, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,8)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨79, true, (70559/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,9) true hs (by decide) (by decide +kernel)
    change (((70559/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,9)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.depth_factors.1
    have hExtra := mul_nonneg (sub_nonneg.mpr (p.square 2).2.1) (p.square 2).2.2.1
    change 0 ≤ (1-(X 2).1)*(X 2).2 at hExtra
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he,hExtra]
  · have he := p.depth_factors.1
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.radial_depth.2
    have hu := hb (⟨459, false, (249/1000)⟩) (by decide +kernel)
    change areaVars W (areaIndex (4,5,9)) ≤ (((249/1000):ℚ):ℝ) at hu
    rw [← signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)] at hu
    have hl := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,9,1)) at hl
    rw [← signed_areaVars_index (5,9,1) true hs (by decide) (by decide +kernel)] at hl
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he hu hl ⊢
    nlinarith only [he,hu,hl]
  · have he := p.projected_budgets.2.t2
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨67, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,7)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨467, true, (27021/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,7) true hs (by decide) (by decide +kernel)
    change (((27021/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,7)) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨56, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,6)) at he
    rw [← hsg] at he
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((285617/1000000),(289191/1000000)), ((531151/1000000),(21407/40000)), ((852737/1000000),(856761/1000000)), ((99179/125000),(862403/1000000)), ((42021/62500),(856761/1000000)), ((208009/250000),(217891/250000)), ((157457/1000000),(88053/500000)), ((219051/500000),(93337/200000)), ((24929/50000),(646133/1000000)), ((473747/1000000),(290181/500000)), ((484967/500000),1), ((285617/1000000),(177237/500000)), ((17289/125000),(65629/200000)), ((860613/1000000),1)]

def box0 : Box := [((31/251),(9469/25000)), ((190233/500000),(31657/55000)), ((529671/1000000),(220/251)), ((255441/500000),(220/251)), ((610071/1000000),(220/251)), ((15531/25000),(220/251)), ((31/251),(208637/500000)), ((88279/250000),(161721/250000)), ((370523/1000000),(678587/1000000)), ((146783/500000),(325673/500000)), ((702049/1000000),1), ((31/251),(244559/500000)), ((31/251),(494063/1000000)), ((732679/1000000),1)]
def cutGroup0 : List Cut := [⟨0,1,true,(177523/1000000)⟩, ⟨1,0,false,(9469/25000)⟩, ⟨1,1,true,(190233/500000)⟩, ⟨1,5,true,(15531/25000)⟩, ⟨2,3,true,(45339/100000)⟩, ⟨3,3,true,(255441/500000)⟩, ⟨3,11,false,(244559/500000)⟩, ⟨4,4,true,(610071/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmppp.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(9469/25000)), ((190233/500000),(31657/55000)), ((142651/250000),(865023/1000000)), ((531253/1000000),(220/251)), ((610071/1000000),(220/251)), ((15531/25000),(220/251)), ((31/251),(208637/500000)), ((88279/250000),(161721/250000)), ((370523/1000000),(678587/1000000)), ((146783/500000),(325673/500000)), ((768559/1000000),1), ((187489/1000000),(113207/250000)), ((31/251),(389929/1000000)), ((733577/1000000),1)]
def cutGroup1 : List Cut := [⟨4,12,false,(389929/1000000)⟩, ⟨4,13,true,(733577/1000000)⟩, ⟨5,2,true,(142651/250000)⟩, ⟨5,11,true,(187489/1000000)⟩, ⟨6,2,false,(865023/1000000)⟩, ⟨6,10,true,(768559/1000000)⟩, ⟨7,3,true,(531253/1000000)⟩, ⟨7,11,false,(113207/250000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(9469/25000)), ((190233/500000),(31657/55000)), ((142651/250000),(865023/1000000)), ((286669/500000),(220/251)), ((610071/1000000),(220/251)), ((15531/25000),(220/251)), ((31/251),(24039/62500)), ((88279/250000),(19303/31250)), ((100883/250000),(678587/1000000)), ((369047/1000000),(155879/250000)), ((768559/1000000),1), ((187489/1000000),(113207/250000)), ((31/251),(389929/1000000)), ((156143/200000),1)]
def cutGroup2 : List Cut := [⟨8,13,true,(156143/200000)⟩, ⟨9,3,true,(286669/500000)⟩, ⟨10,6,false,(24039/62500)⟩, ⟨10,7,false,(19303/31250)⟩, ⟨11,8,true,(100883/250000)⟩, ⟨12,9,true,(302447/1000000)⟩, ⟨13,9,true,(369047/1000000)⟩, ⟨14,9,false,(155879/250000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(9469/25000)), ((100359/250000),(31657/55000)), ((142651/250000),(865023/1000000)), ((286669/500000),(220/251)), ((610071/1000000),(220/251)), ((167569/250000),(220/251)), ((33401/250000),(237591/1000000)), ((88279/250000),(511467/1000000)), ((437279/1000000),(335103/500000)), ((370277/1000000),(155879/250000)), ((768559/1000000),1), ((187489/1000000),(113207/250000)), ((31/251),(389929/1000000)), ((156143/200000),1)]
def cutGroup3 : List Cut := [⟨15,6,true,(33401/250000)⟩, ⟨16,8,false,(335103/500000)⟩, ⟨17,1,true,(100359/250000)⟩, ⟨17,5,true,(167569/250000)⟩, ⟨17,6,false,(237591/1000000)⟩, ⟨17,7,false,(511467/1000000)⟩, ⟨18,9,true,(370277/1000000)⟩, ⟨19,8,true,(437279/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((200609/1000000),(9469/25000)), ((100359/250000),(31657/55000)), ((323487/500000),(865023/1000000)), ((621487/1000000),(220/251)), ((610071/1000000),(865023/1000000)), ((167569/250000),(220/251)), ((33401/250000),(237591/1000000)), ((88279/250000),(511467/1000000)), ((437279/1000000),(335103/500000)), ((370277/1000000),(155879/250000)), ((856541/1000000),1), ((187489/1000000),(113207/250000)), ((31/251),(389929/1000000)), ((211/250),1)]
def cutGroup4 : List Cut := [⟨20,2,true,(610071/1000000)⟩, ⟨20,4,false,(865023/1000000)⟩, ⟨21,3,true,(621487/1000000)⟩, ⟨21,10,true,(412927/500000)⟩, ⟨22,10,true,(856541/1000000)⟩, ⟨23,13,true,(211/250)⟩, ⟨24,0,true,(200609/1000000)⟩, ⟨24,2,true,(323487/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((200609/1000000),(9469/25000)), ((100359/250000),(31657/55000)), ((323487/500000),(862403/1000000)), ((621487/1000000),(862403/1000000)), ((621487/1000000),(862403/1000000)), ((167569/250000),(874137/1000000)), ((33401/250000),(237591/1000000)), ((88279/250000),(511467/1000000)), ((437279/1000000),(335103/500000)), ((370277/1000000),(155879/250000)), ((856541/1000000),1), ((200609/1000000),(113207/250000)), ((69039/500000),(389929/1000000)), ((211/250),1)]
def cutGroup5 : List Cut := [⟨25,11,true,(200609/1000000)⟩, ⟨26,2,false,(862403/1000000)⟩, ⟨27,4,false,(862403/1000000)⟩, ⟨28,3,false,(874137/1000000)⟩, ⟨29,5,false,(874137/1000000)⟩, ⟨30,12,true,(69039/500000)⟩, ⟨31,3,false,(862403/1000000)⟩, ⟨31,4,true,(621487/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((201749/1000000),(185167/500000)), ((426073/1000000),(71081/125000)), ((323487/500000),(862403/1000000)), ((621487/1000000),(862403/1000000)), ((42021/62500),(862403/1000000)), ((44097/62500),(874137/1000000)), ((33401/250000),(237591/1000000)), ((88279/250000),(511467/1000000)), ((437279/1000000),(335103/500000)), ((370277/1000000),(155879/250000)), ((856541/1000000),1), ((200609/1000000),(113207/250000)), ((17289/125000),(65629/200000)), ((211/250),1)]
def cutGroup6 : List Cut := [⟨32,1,false,(71081/125000)⟩, ⟨33,0,true,(201749/1000000)⟩, ⟨1,0,false,(185167/500000)⟩, ⟨1,1,true,(426073/1000000)⟩, ⟨1,5,true,(44097/62500)⟩, ⟨4,4,true,(42021/62500)⟩, ⟨4,12,false,(65629/200000)⟩, ⟨34,12,true,(17289/125000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((201749/1000000),(185167/500000)), ((426073/1000000),(71081/125000)), ((323487/500000),(856761/1000000)), ((623133/1000000),(862403/1000000)), ((42021/62500),(862403/1000000)), ((44097/62500),(217891/250000)), ((34711/250000),(237591/1000000)), ((88279/250000),(511467/1000000)), ((11341/25000),(335103/500000)), ((370277/1000000),(155879/250000)), ((856541/1000000),1), ((213141/1000000),(22021/50000)), ((17289/125000),(65629/200000)), ((860613/1000000),1)]
def cutGroup7 : List Cut := [⟨5,11,true,(213141/1000000)⟩, ⟨6,2,false,(856761/1000000)⟩, ⟨7,11,false,(22021/50000)⟩, ⟨8,5,false,(217891/250000)⟩, ⟨8,13,true,(860613/1000000)⟩, ⟨9,3,true,(623133/1000000)⟩, ⟨35,6,true,(34711/250000)⟩, ⟨11,8,true,(11341/25000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((201749/1000000),(289191/1000000)), ((426073/1000000),(71081/125000)), ((323487/500000),(856761/1000000)), ((623133/1000000),(862403/1000000)), ((42021/62500),(862403/1000000)), ((44097/62500),(217891/250000)), ((157457/1000000),(27263/125000)), ((219051/500000),(511467/1000000)), ((11341/25000),(335103/500000)), ((49783/125000),(290181/500000)), ((856541/1000000),1), ((213141/1000000),(22021/50000)), ((17289/125000),(65629/200000)), ((860613/1000000),1)]
def cutGroup8 : List Cut := [⟨36,7,true,(15017/40000)⟩, ⟨13,9,true,(49783/125000)⟩, ⟨37,9,false,(9414/15625)⟩, ⟨38,0,false,(289191/1000000)⟩, ⟨38,6,false,(27263/125000)⟩, ⟨38,7,true,(219051/500000)⟩, ⟨14,9,false,(290181/500000)⟩, ⟨15,6,true,(157457/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((201749/1000000),(289191/1000000)), ((531151/1000000),(71081/125000)), ((323487/500000),(856761/1000000)), ((623133/1000000),(862403/1000000)), ((42021/62500),(862403/1000000)), ((208009/250000),(217891/250000)), ((157457/1000000),(88053/500000)), ((219051/500000),(93337/200000)), ((24929/50000),(646133/1000000)), ((473747/1000000),(290181/500000)), ((856541/1000000),1), ((213141/1000000),(177237/500000)), ((17289/125000),(65629/200000)), ((860613/1000000),1)]
def cutGroup9 : List Cut := [⟨16,8,false,(646133/1000000)⟩, ⟨17,1,true,(531151/1000000)⟩, ⟨17,5,true,(208009/250000)⟩, ⟨17,6,false,(88053/500000)⟩, ⟨17,7,false,(93337/200000)⟩, ⟨18,8,true,(24929/50000)⟩, ⟨18,9,true,(473747/1000000)⟩, ⟨18,11,false,(177237/500000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((285617/1000000),(289191/1000000)), ((531151/1000000),(21407/40000)), ((852737/1000000),(856761/1000000)), ((99179/125000),(862403/1000000)), ((42021/62500),(856761/1000000)), ((208009/250000),(217891/250000)), ((157457/1000000),(88053/500000)), ((219051/500000),(93337/200000)), ((24929/50000),(646133/1000000)), ((473747/1000000),(290181/500000)), ((484967/500000),1), ((213141/1000000),(177237/500000)), ((17289/125000),(65629/200000)), ((860613/1000000),1)]
def cutGroup10 : List Cut := [⟨20,2,true,(42021/62500)⟩, ⟨20,4,false,(856761/1000000)⟩, ⟨21,3,true,(99179/125000)⟩, ⟨21,10,true,(962503/1000000)⟩, ⟨22,10,true,(484967/500000)⟩, ⟨24,0,true,(285617/1000000)⟩, ⟨24,1,false,(21407/40000)⟩, ⟨24,2,true,(852737/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def cutGroup11 : List Cut := [⟨25,11,true,(285617/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some terminalBox := by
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
  exact hbox

theorem coordinate_false (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state74, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor26.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor26 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : BoundsRpmppp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds true (Bracket.eval W (2,1,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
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
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hkept24 := retain_endpoints hstate23 retainChecked24
  have hstate24 := replayWithCorners_sound hs hx hr hkept24 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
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
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hkept39 := retain_endpoints hstate38 retainChecked39
  have hstate39 := replayWithCorners_sound hs hx hr hkept39 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hkept43 := retain_endpoints hstate42 retainChecked43
  have hstate43 := replayWithCorners_sound hs hx hr hkept43 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hkept48 := retain_endpoints hstate47 retainChecked48
  have hstate48 := replayWithCorners_sound hs hx hr hkept48 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hkept52 := retain_endpoints hstate51 retainChecked52
  have hstate52 := replayWithCorners_sound hs hx hr hkept52 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hkept57 := retain_endpoints hstate56 retainChecked57
  have hstate57 := replayWithCorners_sound hs hx hr hkept57 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hkept62 := retain_endpoints hstate61 retainChecked62
  have hstate62 := replayWithCorners_sound hs hx hr hkept62 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hkept65 := retain_endpoints hstate64 retainChecked65
  have hstate65 := replayWithCorners_sound hs hx hr hkept65 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hkept69 := retain_endpoints hstate68 retainChecked69
  have hstate69 := replayWithCorners_sound hs hx hr hkept69 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hkept71 := retain_endpoints hstate70 retainChecked71
  have hstate71 := replayWithCorners_sound hs hx hr hkept71 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hkept74 := retain_endpoints hstate73 retainChecked74
  have hstate74 := replayWithCorners_sound hs hx hr hkept74 checked74
  exact coordinate_false p hbox hs hstate74


end Stage0

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds true (Bracket.eval W (2,1,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : False := by
  have hbox := BoundsRpmppp.bounds_hold p hc  hAFP hAEQ hAPS hBEQ hBFQ
  exact Stage0.excluded p hc hbox hAFP hAEQ hAPS hBEQ hBFQ hBHP hCQS hHQR

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rpmpppppm
