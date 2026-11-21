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

/-! The scalar contradiction of the HA/RE route Rpmpppmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rpmpppmp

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

def facts : List SFact := [Bracket.fact (9,2,7) true, Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (5,7,0) false, Bracket.fact (6,4,0) false, Bracket.fact (6,8,1) true, Bracket.fact (3,7,5) false, Bracket.fact (7,9,4) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,5) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) true, Bracket.fact (0,4,7) false, Bracket.fact (0,6,9) true, Bracket.fact (2,4,7) true, Bracket.fact (2,5,7) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : BoundsRpmppp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) true :: Bracket.fact (0,4,7) false :: Bracket.fact (0,6,9) true :: Bracket.fact (2,4,7) true :: Bracket.fact (2,5,7) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) true hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) false hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,9) true hAPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) true hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩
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
  let tb17 := (Bracket.fact (6,9,3) false) :: (Bracket.fact (5,7,0) false) :: (Bracket.fact (6,4,0) false) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (3,7,5) false) :: (Bracket.fact (7,9,4) false) :: (Bracket.fact (2,7,8) false) :: (Bracket.fact (2,6,5) false) :: tb9
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central false, .hull 3, false, false⟩, ⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨4, .central true, .hull 2, .hull 4, false, false⟩, ⟨5, .hull 5, .central true, .hull 4, false, false⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨0, .central false, .hull 4, .hull 5, false, false⟩, ⟨0, .hull 5, .central true, .hull 4, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩]) ht9 (by rfl)
  let tb18 := (Bracket.fact (6,9,8) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .central false, .hull 3, .hull 4, false, false⟩]) ht17 (by rfl)
  have hf18 : SFact.Holds W (Bracket.fact (9,2,7) true) := by
    apply Bracket.fact_intro (9,2,7) true
    exact p.entry_cap_outside (k := 6) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb19 := (Bracket.fact (9,2,7) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  exact ht19

def seeds : List Endpoint := [⟨359, false, (189/251)⟩, ⟨128, false, (26152696417/31500500000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨17, false, (128252943/251000000)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨568, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (3160393301/31500500000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨356, true, (279/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨134, true, (22562911/50200000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨259, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (279/1000)⟩, ⟨125, true, (347/500)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (279/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (5490071387/31500500000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩]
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
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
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
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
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
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (3160393301/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-3160393301/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,5) true (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-556731883/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,5,9)]), (-1,[(5,6,7)]), (-1,[(9,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C0

namespace C1
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [[(1,[259]), (-1,[256]), (-1,[569]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,4,5,1,7⟩
def clause : Clause := [[(-1,[45, 17]), (1,[14, 57]), (-1,[47, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,0,5,1,9⟩
def clause : Clause := [[(-1,[25, 129]), (-1,[12, 259]), (1,[29, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,3,4,5,1⟩
def clause : Clause := [[(-1,[234, 125]), (1,[235, 124]), (-1,[123, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨2,4,5,7,9⟩
def clause : Clause := [[(-1,[245, 279]), (1,[247, 259]), (-1,[249, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨2,5,1,6,9⟩
def clause : Clause := [[(-1,[125, 269]), (-1,[256, 129]), (1,[259, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,2,1,6,9⟩
def clause : Clause := [[(1,[125, 569]), (-1,[256, 159]), (-1,[259, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,2,1,7,9⟩
def clause : Clause := [[(1,[125, 579]), (-1,[257, 159]), (-1,[259, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,2,3,5,6⟩
def clause : Clause := [[(1,[123, 156]), (-1,[125, 136]), (-1,[126, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,3,5,6,9⟩
def clause : Clause := [[(-1,[135, 169]), (-1,[136, 159]), (1,[139, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨6,0,4,5,7⟩
def clause : Clause := [[(1,[46, 567]), (-1,[56, 467]), (-1,[67, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨6,0,1,7,9⟩
def clause : Clause := [[(1,[16, 679]), (-1,[67, 169]), (-1,[69, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨7,0,2,5,9⟩
def clause : Clause := [[(1,[27, 579]), (-1,[57, 279]), (-1,[79, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨7,0,5,6,8⟩
def clause : Clause := [[(-1,[57, 678]), (-1,[67, 578]), (1,[78, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨7,4,5,6,8⟩
def clause : Clause := [[(-1,[457, 678]), (-1,[467, 578]), (1,[478, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨9,0,2,5,1⟩
def clause : Clause := [[(-1,[29, 159]), (1,[59, 129]), (-1,[19, 259])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨9,2,4,5,7⟩
def clause : Clause := [[(1,[249, 579]), (-1,[259, 479]), (-1,[279, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 0 4 2 5 1 7
def clause : Clause := [[(-1,[125, 47]), (1,[157, 24]), (-1,[127, 45]), (-1,[257, 14])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 0 4 2 5 1 9
def clause : Clause := [[(1,[125, 49]), (-1,[159, 24]), (-1,[129, 45]), (-1,[259, 14])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 0 4 2 5 7 9
def clause : Clause := [[(-1,[257, 49]), (1,[579, 24]), (-1,[279, 45]), (-1,[259, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 0 4 2 1 6 7
def clause : Clause := [[(-1,[126, 47]), (-1,[167, 24]), (1,[267, 14]), (-1,[127, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 0 4 5 1 6 7
def clause : Clause := [[(-1,[156, 47]), (-1,[167, 45]), (1,[567, 14]), (-1,[157, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 0 4 5 6 7 8
def clause : Clause := [[(1,[567, 48]), (-1,[678, 45]), (-1,[578, 46]), (-1,[568, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 0 5 2 3 1 6
def clause : Clause := [[(-1,[123, 56]), (-1,[136, 25]), (-1,[126, 35]), (1,[236, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 0 7 2 4 5 1
def clause : Clause := [[(-1,[245, 17]), (-1,[145, 27]), (-1,[125, 47]), (1,[124, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 2 5 0 4 1 7
def clause : Clause := [[(-1,[14, 257]), (1,[147, 25]), (-1,[17, 245]), (-1,[47, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 2 5 0 4 1 9
def clause : Clause := [[(-1,[14, 259]), (-1,[149, 25]), (-1,[19, 245]), (1,[49, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 2 5 0 4 7 9
def clause : Clause := [[(-1,[47, 259]), (1,[479, 25]), (-1,[79, 245]), (-1,[49, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 2 5 3 1 6 9
def clause : Clause := [[(-1,[136, 259]), (-1,[169, 235]), (1,[369, 125]), (-1,[139, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 2 1 0 3 5 6
def clause : Clause := [[(-1,[35, 126]), (-1,[356, 12]), (-1,[56, 123]), (1,[36, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 2 9 4 5 1 7
def clause : Clause := [[(-1,[145, 279]), (1,[157, 249]), (-1,[147, 259]), (-1,[457, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 3 1 2 4 6 9
def clause : Clause := [[(-1,[246, 139]), (1,[469, 123]), (-1,[269, 134]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (1,[569, 123]), (-1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 5 6 0 4 1 7
def clause : Clause := [[(1,[14, 567]), (-1,[147, 56]), (-1,[17, 456]), (-1,[47, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 5 7 2 3 4 1
def clause : Clause := [[(-1,[234, 157]), (-1,[134, 257]), (1,[124, 357]), (-1,[123, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 6 7 2 4 5 1
def clause : Clause := [[(-1,[245, 167]), (-1,[145, 267]), (-1,[125, 467]), (1,[124, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 6 7 2 5 1 9
def clause : Clause := [[(1,[125, 679]), (-1,[159, 267]), (-1,[129, 567]), (-1,[259, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 6 9 0 2 4 1
def clause : Clause := [[(-1,[24, 169]), (1,[124, 69]), (-1,[14, 269]), (-1,[12, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 6 9 0 2 5 7
def clause : Clause := [[(-1,[25, 679]), (-1,[257, 69]), (-1,[57, 269]), (1,[27, 569])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (0,1,6,7)
def clause : Clause := [[(-1,[16]), (-1,[67]), (1,[17]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (2,5,6,7)
def clause : Clause := [[(1,[256]), (-1,[267]), (-1,[257]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (1,[279]), (-1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (4,6,7,8)
def clause : Clause := [[(-1,[467]), (-1,[478]), (1,[468]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [[(-1,[567]), (-1,[578]), (1,[568]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.supportPent (4,8,3,2,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C53

namespace C54
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,9)]), (-1,[(4,6,7)]), (-1,[(9,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C54

namespace C55
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,5,1)]), (-1,[(5,6,7)]), (-1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C55

namespace C56
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (2,4,6) 7
def clause : Clause := [[(1,[246]), (-1,[247]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (2,5,6) 7
def clause : Clause := [[(1,[256]), (-1,[257]), (-1,[567]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨5,0,4,6,7⟩
def clause : Clause := [[(1,[45, 567]), (-1,[56, 457]), (-1,[57, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨5,2,6,7,9⟩
def clause : Clause := [[(1,[256, 579]), (-1,[257, 569]), (-1,[259, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨6,2,4,1,7⟩
def clause : Clause := [[(-1,[246, 167]), (-1,[126, 467]), (1,[267, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨6,2,1,7,9⟩
def clause : Clause := [[(1,[126, 679]), (-1,[267, 169]), (-1,[269, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨6,4,5,7,9⟩
def clause : Clause := [[(-1,[456, 679]), (-1,[467, 569]), (1,[469, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨6,4,1,7,9⟩
def clause : Clause := [[(1,[146, 679]), (-1,[467, 169]), (-1,[469, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨6,5,1,7,9⟩
def clause : Clause := [[(1,[156, 679]), (-1,[567, 169]), (-1,[569, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨7,0,2,4,1⟩
def clause : Clause := [[(1,[27, 147]), (-1,[47, 127]), (-1,[17, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨7,2,4,5,6⟩
def clause : Clause := [[(1,[247, 567]), (-1,[257, 467]), (-1,[267, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨7,2,4,1,6⟩
def clause : Clause := [[(-1,[247, 167]), (-1,[127, 467]), (1,[267, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨7,2,1,6,9⟩
def clause : Clause := [[(1,[127, 679]), (-1,[267, 179]), (-1,[279, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨7,4,5,6,9⟩
def clause : Clause := [[(-1,[457, 679]), (-1,[467, 579]), (1,[479, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨7,4,1,6,9⟩
def clause : Clause := [[(1,[147, 679]), (-1,[467, 179]), (-1,[479, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨7,5,1,6,9⟩
def clause : Clause := [[(1,[157, 679]), (-1,[567, 179]), (-1,[579, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨9,4,5,1,6⟩
def clause : Clause := [[(-1,[459, 169]), (1,[149, 569]), (-1,[469, 159])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨9,5,1,6,7⟩
def clause : Clause := [[(-1,[159, 679]), (1,[569, 179]), (-1,[579, 169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 0 4 5 6 7 9
def clause : Clause := [[(1,[567, 49]), (-1,[679, 45]), (-1,[579, 46]), (-1,[569, 47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 0 4 1 6 7 9
def clause : Clause := [[(-1,[167, 49]), (1,[679, 14]), (-1,[179, 46]), (-1,[169, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 0 7 2 5 1 9
def clause : Clause := [[(1,[125, 79]), (-1,[159, 27]), (-1,[129, 57]), (-1,[259, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 2 5 4 1 6 7
def clause : Clause := [[(-1,[146, 257]), (-1,[167, 245]), (-1,[467, 125]), (1,[147, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 2 5 4 1 6 9
def clause : Clause := [[(-1,[146, 259]), (-1,[169, 245]), (1,[469, 125]), (-1,[149, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 2 5 4 6 7 9
def clause : Clause := [[(-1,[467, 259]), (-1,[679, 245]), (1,[479, 256]), (-1,[469, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 2 9 5 1 6 7
def clause : Clause := [[(1,[156, 279]), (-1,[167, 259]), (-1,[567, 129]), (-1,[157, 269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 4 1 2 5 6 9
def clause : Clause := [[(-1,[256, 149]), (1,[569, 124]), (-1,[269, 145]), (-1,[259, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 4 6 2 5 1 7
def clause : Clause := [[(-1,[125, 467]), (1,[157, 246]), (-1,[127, 456]), (-1,[257, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 4 6 2 5 1 9
def clause : Clause := [[(1,[125, 469]), (-1,[159, 246]), (-1,[129, 456]), (-1,[259, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 4 6 2 5 7 9
def clause : Clause := [[(-1,[257, 469]), (1,[579, 246]), (-1,[279, 456]), (-1,[259, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 5 6 0 4 7 9
def clause : Clause := [[(-1,[47, 569]), (-1,[479, 56]), (-1,[79, 456]), (1,[49, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 5 9 2 4 1 6
def clause : Clause := [[(1,[124, 569]), (-1,[146, 259]), (-1,[126, 459]), (-1,[246, 159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 1 6 0 4 7 9
def clause : Clause := [[(-1,[47, 169]), (-1,[479, 16]), (1,[79, 146]), (-1,[49, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨signed_clause hs C0.terms (by
      have hS := p.triangle_spread (i := 1) (j := 5) (k := 6) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 5) (c := 9) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 5) (c := 9) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 5)|+|sarea (W 6) (W 7) (W 9)| ≤ sarea (W 2) (W 5) (W 9) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 5) := Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C0.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 5) (W 6) (W 7),sarea_cycle (W 9) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,3,2,6) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C54.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 6) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 9) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 9) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 9)| ≤ sarea (W 2) (W 4) (W 9) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 4) := Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C54.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 9) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C55.terms (by
      have hS := p.triangle_spread (i := 1) (j := 5) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 5) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 5) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 5)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 2) (W 5) (W 1) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 5) := Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C55.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 5) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [2, 17], ⟨567, false, (153139/1000000)⟩⟩, ⟨.polynomial 0, [3, 24], ⟨679, false, (153139/1000000)⟩⟩, ⟨.polynomial 1, [7, 49, 42], ⟨147, false, (100899/200000)⟩⟩, ⟨.polynomial 2, [5, 46, 41], ⟨569, false, (380989/1000000)⟩⟩, ⟨.polynomial 3, [6, 46, 41], ⟨579, false, (380989/1000000)⟩⟩, ⟨.polynomial 4, [68, 63, 66, 65, 18], ⟨57, true, (19807/200000)⟩⟩, ⟨.polynomial 5, [72, 45, 71, 47, 9], ⟨29, true, (107811/1000000)⟩⟩, ⟨.polynomial 6, [60, 51, 59, 57, 12], ⟨235, true, (6239/50000)⟩⟩]
def state0 : List Endpoint := [⟨235, true, (6239/50000)⟩, ⟨29, true, (107811/1000000)⟩, ⟨57, true, (19807/200000)⟩, ⟨579, false, (380989/1000000)⟩, ⟨569, false, (380989/1000000)⟩, ⟨147, false, (100899/200000)⟩, ⟨679, false, (153139/1000000)⟩, ⟨567, false, (153139/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [60, 54, 59, 57, 9], ⟨234, true, (1703/15625)⟩⟩, ⟨.polynomial 8, [59, 46, 54, 51, 11], ⟨247, true, (72623/500000)⟩⟩, ⟨.polynomial 9, [54, 48, 53, 49, 12], ⟨126, true, (120173/1000000)⟩⟩, ⟨.polynomial 10, [14, 7, 54, 35, 52], ⟨156, false, (52923/125000)⟩⟩, ⟨.polynomial 11, [15, 7, 54, 36, 53], ⟨157, false, (448309/1000000)⟩⟩, ⟨.polynomial 12, [57, 45, 2, 47, 1], ⟨123, true, (4731/15625)⟩⟩, ⟨.polynomial 12, [58, 46, 3, 48, 21], ⟨156, true, (48559/250000)⟩⟩, ⟨.polynomial 13, [49, 34, 47, 39, 3], ⟨139, true, (5471/40000)⟩⟩]
def state1 : List Endpoint := [⟨139, true, (5471/40000)⟩, ⟨156, true, (48559/250000)⟩, ⟨123, true, (4731/15625)⟩, ⟨157, false, (448309/1000000)⟩, ⟨156, false, (52923/125000)⟩, ⟨126, true, (120173/1000000)⟩, ⟨247, true, (72623/500000)⟩, ⟨234, true, (1703/15625)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 14, [75, 41, 72, 45, 15], ⟨46, true, (58703/500000)⟩⟩, ⟨.polynomial 15, [73, 36, 72, 37, 15], ⟨16, true, (28239/250000)⟩⟩, ⟨.polynomial 16, [12, 55, 72, 60, 13], ⟨27, true, (35157/250000)⟩⟩, ⟨.polynomial 17, [13, 37, 75, 40, 18], ⟨78, true, (116621/1000000)⟩⟩, ⟨.polynomial 18, [48, 38, 45, 41, 19], ⟨478, true, (28239/250000)⟩⟩, ⟨.polynomial 19, [14, 45, 78, 62, 31], ⟨129, true, (14123/125000)⟩⟩, ⟨.polynomial 20, [67, 46, 0, 48, 24], ⟨149, true, (24917/250000)⟩⟩, ⟨.polynomial 21, [27, 18, 60, 49, 64], ⟨479, false, (443787/1000000)⟩⟩]
def state2 : List Endpoint := [⟨479, false, (443787/1000000)⟩, ⟨149, true, (24917/250000)⟩, ⟨129, true, (14123/125000)⟩, ⟨478, true, (28239/250000)⟩, ⟨78, true, (116621/1000000)⟩, ⟨27, true, (35157/250000)⟩, ⟨16, true, (28239/250000)⟩, ⟨46, true, (58703/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 22, [68, 85, 64, 87, 66, 86, 40], ⟨157, true, (40323/200000)⟩⟩, ⟨.polynomial 22, [69, 86, 65, 88, 67, 87, 12], ⟨24, true, (310309/1000000)⟩⟩, ⟨.polynomial 23, [50, 0, 4, 89, 67, 88, 29], ⟨49, true, (57707/200000)⟩⟩, ⟨.polynomial 24, [69, 0, 64, 90, 68, 88, 22], ⟨24, true, (91867/250000)⟩⟩, ⟨.polynomial 25, [17, 89, 48, 0, 68, 11, 41], ⟨267, true, (103729/1000000)⟩⟩, ⟨.polynomial 26, [14, 90, 49, 92, 4, 12, 28], ⟨14, true, (37837/100000)⟩⟩, ⟨.polynomial 27, [48, 93, 51, 13, 52, 91, 29], ⟨48, true, (13863/40000)⟩⟩, ⟨.polynomial 28, [17, 90, 63, 97, 20, 95, 42], ⟨236, true, (22303/125000)⟩⟩]
def state3 : List Endpoint := [⟨236, true, (22303/125000)⟩, ⟨48, true, (13863/40000)⟩, ⟨14, true, (37837/100000)⟩, ⟨267, true, (103729/1000000)⟩, ⟨24, true, (91867/250000)⟩, ⟨49, true, (57707/200000)⟩, ⟨24, true, (310309/1000000)⟩, ⟨157, true, (40323/200000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 29, [82, 90, 62, 13, 76, 93, 37], ⟨57, true, (28919/200000)⟩⟩, ⟨.polynomial 30, [3, 75, 91, 83, 94, 77, 48], ⟨147, true, (209503/1000000)⟩⟩, ⟨.polynomial 30, [4, 76, 92, 84, 95, 78, 31], ⟨25, true, (143269/500000)⟩⟩, ⟨.polynomial 31, [5, 76, 12, 0, 92, 85, 38], ⟨49, true, (364683/1000000)⟩⟩, ⟨.polynomial 32, [97, 77, 90, 86, 0, 78, 12], ⟨25, true, (322867/1000000)⟩⟩, ⟨.polynomial 33, [69, 78, 56, 29, 21, 80, 40], ⟨369, true, (34047/250000)⟩⟩, ⟨.polynomial 34, [102, 27, 71, 103, 97, 24, 41], ⟨36, true, (1403/10000)⟩⟩, ⟨.polynomial 35, [69, 76, 5, 80, 67, 17, 43], ⟨157, true, (6787/31250)⟩⟩]
def state4 : List Endpoint := [⟨157, true, (6787/31250)⟩, ⟨36, true, (1403/10000)⟩, ⟨369, true, (34047/250000)⟩, ⟨25, true, (322867/1000000)⟩, ⟨49, true, (364683/1000000)⟩, ⟨25, true, (143269/500000)⟩, ⟨147, true, (209503/1000000)⟩, ⟨57, true, (28919/200000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨157, true, (6787/31250)⟩, ⟨36, true, (1403/10000)⟩, ⟨369, true, (34047/250000)⟩, ⟨25, true, (322867/1000000)⟩, ⟨147, true, (209503/1000000)⟩, ⟨57, true, (28919/200000)⟩, ⟨236, true, (22303/125000)⟩, ⟨48, true, (13863/40000)⟩, ⟨267, true, (103729/1000000)⟩, ⟨24, true, (91867/250000)⟩, ⟨149, true, (24917/250000)⟩, ⟨129, true, (14123/125000)⟩, ⟨478, true, (28239/250000)⟩, ⟨78, true, (116621/1000000)⟩, ⟨16, true, (28239/250000)⟩, ⟨139, true, (5471/40000)⟩, ⟨156, true, (48559/250000)⟩, ⟨247, true, (72623/500000)⟩, ⟨234, true, (1703/15625)⟩, ⟨29, true, (107811/1000000)⟩, ⟨569, false, (380989/1000000)⟩, ⟨567, false, (153139/1000000)⟩, ⟨359, false, (189/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨17, false, (128252943/251000000)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨25, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (3160393301/31500500000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨134, true, (22562911/50200000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨259, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (279/1000)⟩, ⟨125, true, (347/500)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (279/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (5490071387/31500500000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 6, 7, 8, 9, 11, 12, 17, 18, 19, 20, 22, 24, 25, 30, 31, 33, 36, 39, 40, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 58, 59, 60, 61, 64, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 78, 81, 82, 83, 84, 85, 88, 90, 96, 97, 98, 99, 101, 103, 105] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 36, [59, 15, 53, 51, 58, 49, 28], ⟨469, true, (43789/200000)⟩⟩, ⟨.polynomial 37, [57, 16, 54, 51, 55, 50, 29], ⟨569, true, (28781/125000)⟩⟩, ⟨.polynomial 37, [58, 17, 55, 52, 56, 51, 22], ⟨123, true, (19943/50000)⟩⟩, ⟨.polynomial 38, [7, 67, 66, 49, 68, 19, 24], ⟨14, true, (106993/250000)⟩⟩, ⟨.polynomial 39, [22, 4, 55, 59, 1, 49, 30], ⟨357, true, (117017/1000000)⟩⟩, ⟨.polynomial 40, [65, 44, 52, 13, 62, 47, 31], ⟨567, true, (1053/10000)⟩⟩, ⟨.polynomial 41, [47, 14, 17, 0, 60, 45, 30], ⟨679, true, (20513/200000)⟩⟩, ⟨.polynomial 42, [16, 45, 3, 60, 74, 6, 33], ⟨69, true, (10763/100000)⟩⟩]
def state5 : List Endpoint := [⟨69, true, (10763/100000)⟩, ⟨679, true, (20513/200000)⟩, ⟨567, true, (1053/10000)⟩, ⟨357, true, (117017/1000000)⟩, ⟨14, true, (106993/250000)⟩, ⟨123, true, (19943/50000)⟩, ⟨569, true, (28781/125000)⟩, ⟨469, true, (43789/200000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 43, [11, 1, 63, 0, 13, 61, 28], ⟨27, true, (74243/500000)⟩⟩, ⟨.polynomial 44, [0, 14, 64], ⟨25, true, (386081/1000000)⟩⟩, ⟨.polynomial 45, [24, 71, 49], ⟨17, true, (74739/250000)⟩⟩, ⟨.polynomial 46, [37, 28, 15], ⟨127, false, (260873/500000)⟩⟩, ⟨.polynomial 47, [37, 65, 11], ⟨246, false, (11291/20000)⟩⟩, ⟨.polynomial 48, [68, 21, 7], ⟨256, true, (302029/1000000)⟩⟩, ⟨.polynomial 49, [37, 67, 12], ⟨256, false, (429741/1000000)⟩⟩, ⟨.polynomial 50, [23, 68, 8], ⟨279, true, (149647/500000)⟩⟩]
def state6 : List Endpoint := [⟨279, true, (149647/500000)⟩, ⟨256, false, (429741/1000000)⟩, ⟨256, true, (302029/1000000)⟩, ⟨246, false, (11291/20000)⟩, ⟨127, false, (260873/500000)⟩, ⟨17, true, (74739/250000)⟩, ⟨25, true, (386081/1000000)⟩, ⟨27, true, (74243/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 51, [58, 28, 53], ⟨468, true, (74739/250000)⟩⟩, ⟨.polynomial 52, [11, 57, 54], ⟨568, true, (2913/10000)⟩⟩, ⟨.polynomial 53, [1, 5], ⟨248, true, (66987/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [55, 74, 24, 10, 26, 0, 63], ⟨478, true, (135763/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [55, 69, 34, 21, 86, 72, 67], ⟨456, true, (130661/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 5,6, false⟩, [54, 1, 34, 86, 85, 0, 3], ⟨567, true, (30831/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [54, 38, 36, 86, 87, 67, 26], ⟨467, true, (13677/125000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 2,1, false⟩, [53, 62, 84, 37, 90, 11], ⟨126, false, (19681/62500)⟩⟩]
def state7 : List Endpoint := [⟨126, false, (19681/62500)⟩, ⟨467, true, (13677/125000)⟩, ⟨567, true, (30831/250000)⟩, ⟨456, true, (130661/1000000)⟩, ⟨478, true, (135763/1000000)⟩, ⟨248, true, (66987/500000)⟩, ⟨568, true, (2913/10000)⟩, ⟨468, true, (74739/250000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨126, false, (19681/62500)⟩, ⟨467, true, (13677/125000)⟩, ⟨567, true, (30831/250000)⟩, ⟨456, true, (130661/1000000)⟩, ⟨279, true, (149647/500000)⟩, ⟨256, false, (429741/1000000)⟩, ⟨256, true, (302029/1000000)⟩, ⟨17, true, (74739/250000)⟩, ⟨25, true, (386081/1000000)⟩, ⟨69, true, (10763/100000)⟩, ⟨679, true, (20513/200000)⟩, ⟨357, true, (117017/1000000)⟩, ⟨569, true, (28781/125000)⟩, ⟨369, true, (34047/250000)⟩, ⟨57, true, (28919/200000)⟩, ⟨236, true, (22303/125000)⟩, ⟨267, true, (103729/1000000)⟩, ⟨149, true, (24917/250000)⟩, ⟨129, true, (14123/125000)⟩, ⟨139, true, (5471/40000)⟩, ⟨29, true, (107811/1000000)⟩, ⟨359, false, (189/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨259, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨249, true, (347/500)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 8, 9, 10, 13, 14, 16, 17, 19, 22, 26, 29, 30, 32, 34, 35, 39, 43, 46, 47, 48, 50, 51, 53, 55, 58, 62, 63, 65, 67, 69, 71, 72, 77, 78, 79, 81, 82, 84, 85, 86, 88, 89, 91] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,3,9), 6, 3,5, true⟩, [25, 13, 36, 15, 26, 21], ⟨356, false, (659989/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 2,1, false⟩, [6, 3, 17, 39, 24, 1], ⟨127, false, (484973/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 5,9, false⟩, [7, 4, 18, 40, 39, 14], ⟨579, true, (124493/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,1, true⟩, [25, 15, 39, 9, 42, 21], ⟨126, true, (131033/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,1, true⟩, [26, 16, 40, 10, 28, 38, 21], ⟨146, false, (361441/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 0,2, false⟩, [27, 2, 9, 43, 13, 25], ⟨27, true, (166773/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 2,4, false⟩, [28, 3, 10, 44, 47, 46], ⟨247, true, (149577/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 2,9, false⟩, [29, 4, 11, 45, 29], ⟨279, false, (411003/1000000)⟩⟩]
def state8 : List Endpoint := [⟨279, false, (411003/1000000)⟩, ⟨247, true, (149577/1000000)⟩, ⟨27, true, (166773/1000000)⟩, ⟨146, false, (361441/1000000)⟩, ⟨126, true, (131033/1000000)⟩, ⟨579, true, (124493/500000)⟩, ⟨127, false, (484973/1000000)⟩, ⟨356, false, (659989/1000000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,5,9), 7, 4,1, true⟩, [30, 5, 12, 46, 32, 42, 25], ⟨147, false, (44807/125000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 5,1, true⟩, [31, 6, 13, 47, 32, 40], ⟨157, false, (390567/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 5,9, true⟩, [32, 7, 14, 48, 32], ⟨579, false, (72139/200000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,9, false⟩, [9, 41, 27, 7, 48, 42, 8], ⟨569, true, (125197/500000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 0,1, true⟩, [4, 22, 48, 28, 58, 19, 55], ⟨16, true, (69801/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 1,9, true⟩, [12, 15, 48, 24, 32, 44, 42], ⟨179, true, (101179/1000000)⟩⟩, ⟨.polynomial 54, [15, 24], ⟨249, true, (718831/1000000)⟩⟩, ⟨.polynomial 55, [17, 45], ⟨125, true, (361587/500000)⟩⟩]
def state9 : List Endpoint := [⟨125, true, (361587/500000)⟩, ⟨249, true, (718831/1000000)⟩, ⟨179, true, (101179/1000000)⟩, ⟨16, true, (69801/500000)⟩, ⟨569, true, (125197/500000)⟩, ⟨579, false, (72139/200000)⟩, ⟨157, false, (390567/1000000)⟩, ⟨147, false, (44807/125000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 0, [18, 26], ⟨259, true, (732739/1000000)⟩⟩, ⟨.polynomial 0, [39, 27], ⟨567, false, (71787/500000)⟩⟩, ⟨.polynomial 0, [40, 20], ⟨679, false, (24563/200000)⟩⟩, ⟨.polynomial 56, [13, 33, 57], ⟨25, true, (25273/62500)⟩⟩, ⟨.polynomial 57, [7, 62, 50], ⟨17, true, (162801/500000)⟩⟩, ⟨.polynomial 58, [14, 37, 22], ⟨246, true, (181361/500000)⟩⟩, ⟨.polynomial 59, [60, 38, 24], ⟨256, true, (320053/1000000)⟩⟩, ⟨.polynomial 2, [45, 59, 11], ⟨256, false, (81919/200000)⟩⟩]
def state10 : List Endpoint := [⟨256, false, (81919/200000)⟩, ⟨256, true, (320053/1000000)⟩, ⟨246, true, (181361/500000)⟩, ⟨17, true, (162801/500000)⟩, ⟨25, true, (25273/62500)⟩, ⟨679, false, (24563/200000)⟩, ⟨567, false, (71787/500000)⟩, ⟨259, true, (732739/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 2, [46, 1, 60], ⟨569, false, (10623/31250)⟩⟩, ⟨.polynomial 60, [21, 41, 55], ⟨127, true, (163881/500000)⟩⟩, ⟨.polynomial 5, [6, 44, 72, 9, 49], ⟨29, true, (67811/500000)⟩⟩, ⟨.polynomial 8, [68, 31, 12, 65, 49], ⟨247, true, (152643/1000000)⟩⟩, ⟨.polynomial 9, [12, 64, 5, 46, 50], ⟨126, true, (6867/50000)⟩⟩, ⟨.polynomial 61, [73, 62, 43, 32, 11], ⟨45, true, (19183/100000)⟩⟩, ⟨.polynomial 10, [53, 5, 7, 61, 13], ⟨156, false, (69753/200000)⟩⟩, ⟨.polynomial 62, [69, 19, 14, 33, 7], ⟨579, true, (277471/1000000)⟩⟩]
def state11 : List Endpoint := [⟨579, true, (277471/1000000)⟩, ⟨156, false, (69753/200000)⟩, ⟨45, true, (19183/100000)⟩, ⟨126, true, (6867/50000)⟩, ⟨247, true, (152643/1000000)⟩, ⟨29, true, (67811/500000)⟩, ⟨127, true, (163881/500000)⟩, ⟨569, false, (10623/31250)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨579, true, (277471/1000000)⟩, ⟨156, false, (69753/200000)⟩, ⟨45, true, (19183/100000)⟩, ⟨126, true, (6867/50000)⟩, ⟨247, true, (152643/1000000)⟩, ⟨29, true, (67811/500000)⟩, ⟨127, true, (163881/500000)⟩, ⟨256, false, (81919/200000)⟩, ⟨246, true, (181361/500000)⟩, ⟨17, true, (162801/500000)⟩, ⟨679, false, (24563/200000)⟩, ⟨567, false, (71787/500000)⟩, ⟨259, true, (732739/1000000)⟩, ⟨125, true, (361587/500000)⟩, ⟨179, true, (101179/1000000)⟩, ⟨569, true, (125197/500000)⟩, ⟨579, false, (72139/200000)⟩, ⟨157, false, (390567/1000000)⟩, ⟨147, false, (44807/125000)⟩, ⟨146, false, (361441/1000000)⟩, ⟨467, true, (13677/125000)⟩, ⟨567, true, (30831/250000)⟩, ⟨456, true, (130661/1000000)⟩, ⟨279, true, (149647/500000)⟩, ⟨69, true, (10763/100000)⟩, ⟨679, true, (20513/200000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 13, 14, 15, 16, 18, 20, 21, 22, 23, 27, 33, 34, 35, 36, 41, 42, 55, 56, 59, 60, 61, 62, 63, 64, 65, 66, 68, 70, 73, 74, 75, 76, 77] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.polynomial 14, [41, 20, 39, 22, 11], ⟨46, true, (155509/1000000)⟩⟩, ⟨.polynomial 15, [40, 31, 25, 32, 11], ⟨16, true, (37981/250000)⟩⟩, ⟨.polynomial 63, [10, 33, 5, 22, 21], ⟨267, true, (26981/200000)⟩⟩, ⟨.polynomial 64, [0, 33, 39, 34, 13], ⟨126, true, (172577/1000000)⟩⟩, ⟨.polynomial 65, [26, 29, 24, 19, 15], ⟨469, true, (142081/500000)⟩⟩, ⟨.polynomial 66, [25, 35, 0, 36, 15], ⟨146, true, (298031/1000000)⟩⟩, ⟨.polynomial 67, [7, 16, 27, 36, 37], ⟨569, false, (337253/1000000)⟩⟩, ⟨.polynomial 68, [49, 13, 16, 11, 25], ⟨27, true, (223689/1000000)⟩⟩]
def state12 : List Endpoint := [⟨27, true, (223689/1000000)⟩, ⟨569, false, (337253/1000000)⟩, ⟨146, true, (298031/1000000)⟩, ⟨469, true, (142081/500000)⟩, ⟨126, true, (172577/1000000)⟩, ⟨267, true, (26981/200000)⟩, ⟨16, true, (37981/250000)⟩, ⟨46, true, (155509/1000000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 69, [45, 28, 5, 42, 19], ⟨247, true, (79129/500000)⟩⟩, ⟨.polynomial 70, [0, 40, 15, 29, 27], ⟨267, true, (70553/500000)⟩⟩, ⟨.polynomial 71, [0, 24, 33, 41, 20], ⟨127, true, (85721/250000)⟩⟩, ⟨.polynomial 72, [45, 36, 31, 11, 22], ⟨479, true, (277893/1000000)⟩⟩, ⟨.polynomial 73, [32, 26, 0, 43, 30], ⟨679, true, (51491/500000)⟩⟩, ⟨.polynomial 73, [31, 23, 33, 27, 44], ⟨479, false, (11073/31250)⟩⟩, ⟨.polynomial 74, [35, 28, 14, 45, 24], ⟨157, true, (311709/1000000)⟩⟩, ⟨.polynomial 19, [20, 47, 55, 27, 43], ⟨129, true, (122361/1000000)⟩⟩]
def state13 : List Endpoint := [⟨129, true, (122361/1000000)⟩, ⟨157, true, (311709/1000000)⟩, ⟨479, false, (11073/31250)⟩, ⟨679, true, (51491/500000)⟩, ⟨479, true, (277893/1000000)⟩, ⟨127, true, (85721/250000)⟩, ⟨267, true, (70553/500000)⟩, ⟨247, true, (79129/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 75, [49, 46, 11, 48, 9], ⟨149, true, (20801/200000)⟩⟩, ⟨.polynomial 76, [49, 4, 17, 47, 10], ⟨179, true, (6557/62500)⟩⟩, ⟨.polynomial 77, [5, 20, 18, 17, 33, 60, 29], ⟨49, true, (600323/1000000)⟩⟩, ⟨.polynomial 78, [29, 48, 1, 18, 49, 61, 50], ⟨49, false, (725963/1000000)⟩⟩, ⟨.polynomial 78, [51, 1, 2, 19, 50, 62, 49], ⟨679, true, (107297/1000000)⟩⟩, ⟨.polynomial 78, [52, 2, 3, 20, 51, 63, 31], ⟨14, true, (657849/1000000)⟩⟩, ⟨.polynomial 29, [60, 31, 57, 14, 35, 64, 49], ⟨57, true, (83969/500000)⟩⟩, ⟨.polynomial 79, [55, 15, 7, 0, 35, 32, 49], ⟨79, true, (4169/12500)⟩⟩]
def state14 : List Endpoint := [⟨79, true, (4169/12500)⟩, ⟨57, true, (83969/500000)⟩, ⟨14, true, (657849/1000000)⟩, ⟨679, true, (107297/1000000)⟩, ⟨49, false, (725963/1000000)⟩, ⟨49, true, (600323/1000000)⟩, ⟨179, true, (6557/62500)⟩, ⟨149, true, (20801/200000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 30, [2, 61, 33, 62, 66, 37, 42], ⟨25, true, (100849/200000)⟩⟩, ⟨.polynomial 31, [3, 37, 8, 0, 65, 63, 5], ⟨125, true, (189203/250000)⟩⟩, ⟨.polynomial 80, [20, 63, 57, 64, 46, 0, 44], ⟨256, true, (350019/1000000)⟩⟩, ⟨.polynomial 81, [21, 39, 57, 65, 10, 0, 53], ⟨469, true, (321357/1000000)⟩⟩, ⟨.polynomial 82, [48, 40, 7, 66, 0, 65, 35], ⟨479, true, (38849/125000)⟩⟩, ⟨.polynomial 82, [49, 41, 8, 67, 1, 66, 15], ⟨256, true, (17963/50000)⟩⟩, ⟨.polynomial 83, [61, 42, 51, 14, 15, 66, 31], ⟨279, true, (160887/500000)⟩⟩, ⟨.polynomial 84, [1, 14, 67, 66, 43, 25, 58], ⟨569, true, (76221/250000)⟩⟩]
def state15 : List Endpoint := [⟨569, true, (76221/250000)⟩, ⟨279, true, (160887/500000)⟩, ⟨256, true, (17963/50000)⟩, ⟨479, true, (38849/125000)⟩, ⟨469, true, (321357/1000000)⟩, ⟨256, true, (350019/1000000)⟩, ⟨125, true, (189203/250000)⟩, ⟨25, true, (100849/200000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def kept16 : List Endpoint := [⟨569, true, (76221/250000)⟩, ⟨279, true, (160887/500000)⟩, ⟨479, true, (38849/125000)⟩, ⟨125, true, (189203/250000)⟩, ⟨79, true, (4169/12500)⟩, ⟨49, false, (725963/1000000)⟩, ⟨129, true, (122361/1000000)⟩, ⟨127, true, (85721/250000)⟩, ⟨569, false, (337253/1000000)⟩, ⟨146, true, (298031/1000000)⟩, ⟨126, true, (172577/1000000)⟩, ⟨16, true, (37981/250000)⟩, ⟨567, false, (71787/500000)⟩, ⟨259, true, (732739/1000000)⟩, ⟨579, false, (72139/200000)⟩, ⟨157, false, (390567/1000000)⟩, ⟨467, true, (13677/125000)⟩, ⟨456, true, (130661/1000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩]
theorem retainChecked16 : references state15 [0, 1, 3, 6, 8, 12, 16, 21, 25, 26, 28, 30, 43, 44, 48, 49, 52, 54, 58, 59, 62, 63, 64, 65, 69, 73, 74] = some kept16 := by decide +kernel

def steps16 : List Step := [⟨.polynomial 85, [3, 16, 7, 17, 24, 9, 15], ⟨246, true, (397693/1000000)⟩⟩, ⟨.polynomial 86, [23, 0, 7, 18, 14, 10, 19], ⟨469, true, (10103/31250)⟩⟩, ⟨.polynomial 87, [26, 0, 3, 19, 15, 18, 16], ⟨246, true, (422193/1000000)⟩⟩, ⟨.polynomial 88, [8, 15, 29, 3, 5, 28, 20], ⟨79, false, (89873/250000)⟩⟩, ⟨.polynomial 88, [30, 4, 6, 29, 8, 21, 16], ⟨49, true, (702327/1000000)⟩⟩, ⟨.polynomial 89, [24, 13, 15, 28, 2, 27, 18], ⟨146, false, (32793/100000)⟩⟩, ⟨.polynomial 90, [2, 0, 8, 17, 1, 27, 26], ⟨47, false, (28791/500000)⟩⟩]
def state16 : List Endpoint := [⟨47, false, (28791/500000)⟩, ⟨146, false, (32793/100000)⟩, ⟨49, true, (702327/1000000)⟩, ⟨79, false, (89873/250000)⟩, ⟨246, true, (422193/1000000)⟩, ⟨469, true, (10103/31250)⟩, ⟨246, true, (397693/1000000)⟩] ++ kept16
theorem checked16 : replayWithCorners facts clauses kept16 steps16 = some state16 := by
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
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9))) : False := by
  have hs := signs_hold p hc hbox hAFP hAEQ hAPS hBEQ hBFQ hBHP hBPS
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
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
  have hstate11 := replayWithCorners_sound hs hx hr hstate10 checked11
  have hkept12 := retain_endpoints hstate11 retainChecked12
  have hstate12 := replayWithCorners_sound hs hx hr hkept12 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hkept16 := retain_endpoints hstate15 retainChecked16
  have hstate16 := replayWithCorners_sound hs hx hr hkept16 checked16
  exact false_of_endpoints (index := areaIndex (0,4,7))
    (l := 33) (u := 0) (low := (93/1000)) (high := (28791/500000))
    hstate16 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9))) : False := by
  have hbox := BoundsRpmppp.bounds_hold p hc  hAFP hAEQ hAPS hBEQ hBFQ
  exact Stage0.excluded p hc hbox hAFP hAEQ hAPS hBEQ hBFQ hBHP hBPS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rpmpppmp
