module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BCFS
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BCFSBoundsRppmpm

/-! The scalar contradiction of the BC/FS route Rppmpmmpm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.Rppmpmmpm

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

open UpperSigns.BC_FS (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (7,9,4) false, Bracket.fact (7,4,0) false, Bracket.fact (6,2,1) false, Bracket.fact (6,0,3) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,5) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRppmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-442239527/2500000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((7896394745593/251000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((20714972463/5500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-272524439/3150050000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,4,7) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-1609419764179/31375000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,1,7) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-6552319038269/86281250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,7,8) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-132100533/2000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((59299660335633/1380500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-92980001443/2200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (5,7,8) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  let tb16 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (7,4,0) false) :: (Bracket.fact (6,2,1) false) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,5) false) :: (Bracket.fact (2,6,8) false) :: tb9
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨7, .central false, .hull 2, .hull 3, false, false⟩, ⟨0, .central true, .hull 4, .hull 5, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht9 (by rfl)
  exact ht16

def seeds : List Endpoint := [⟨137, false, (12441898589133/25100000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨127, false, (5972380859/12600200000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨237, false, (29616111/50200000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (25786709301/31500500000)⟩, ⟨12, false, (49177611/125500000)⟩, ⟨25, false, (41768214389971/62750000000000)⟩, ⟨24, false, (40895905389971/62750000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨347, true, (59102886117/250000000000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (5713790699/31500500000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (568309/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmpm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,1,7) false (12441898589133/25100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 3 1 7 false
              [(1,[2, 9]), (1,[5, 8]), (-1,[2, 5])] ((12441898589133/25100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,7) false (5972380859/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 2 1 7 false
              [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5])] ((5972380859/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,7) true (29616111/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 2 3 7 true
              [(1,[2, 9]), (-1,[1, 9])] ((29616111/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (25786709301/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((25786709301/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,1) true (49177611/125500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 2 1 true
              [(1,[1, 5]), (-1,[0, 1])] ((49177611/125500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (41768214389971/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((41768214389971/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (40895905389971/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((40895905389971/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (59102886117/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-59102886117/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (5713790699/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-5713790699/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (568309/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-568309/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [[(1,[135]), (-1,[357]), (-1,[157]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,5,1,6,7⟩
def clause : Clause := [[(-1,[135, 367]), (1,[356, 137]), (-1,[357, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨4,2,1,7,9⟩
def clause : Clause := [[(1,[124, 479]), (-1,[247, 149]), (-1,[249, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(-1,[35, 157]), (1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,2,3,4,7⟩
def clause : Clause := [[(-1,[123, 147]), (-1,[124, 137]), (1,[127, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(1,[134, 157]), (-1,[135, 147]), (-1,[137, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨7,0,3,5,1⟩
def clause : Clause := [[(-1,[37, 157]), (-1,[57, 137]), (1,[17, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 0 2 3 4 1 7
def clause : Clause := [[(1,[134, 27]), (-1,[147, 23]), (-1,[137, 24]), (-1,[347, 12])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 0 5 3 4 1 7
def clause : Clause := [[(-1,[134, 57]), (-1,[147, 35]), (-1,[137, 45]), (1,[347, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 2 6 3 4 1 7
def clause : Clause := [[(-1,[134, 267]), (-1,[147, 236]), (-1,[137, 246]), (1,[347, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 3 1 0 4 5 7
def clause : Clause := [[(-1,[45, 137]), (-1,[457, 13]), (-1,[57, 134]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 3 6 2 4 1 7
def clause : Clause := [[(-1,[124, 367]), (-1,[147, 236]), (1,[127, 346]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 3 7 2 4 5 6
def clause : Clause := [[(-1,[245, 367]), (1,[456, 237]), (-1,[256, 347]), (-1,[246, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 4 1 0 3 5 7
def clause : Clause := [[(-1,[35, 147]), (1,[357, 14]), (-1,[57, 134]), (-1,[37, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 5 7 0 2 4 1
def clause : Clause := [[(-1,[24, 157]), (-1,[124, 57]), (1,[14, 257]), (-1,[12, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 6 7 2 4 1 9
def clause : Clause := [[(-1,[124, 679]), (-1,[149, 267]), (-1,[129, 467]), (1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 6 7 3 4 5 1
def clause : Clause := [[(-1,[345, 167]), (-1,[145, 367]), (1,[135, 467]), (-1,[134, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(-1,[136]), (-1,[367]), (1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.supportPent (3,2,0,1,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C26

namespace C27
def rel : Relation := Relation.supportPent (2,3,8,4,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C27

namespace C28
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C28

namespace C29
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C29

namespace C30
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C30

namespace C31
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.plucker ⟨3,0,2,5,1⟩
def clause : Clause := [[(-1,[23, 135]), (1,[35, 123]), (-1,[13, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.plucker ⟨3,0,1,6,7⟩
def clause : Clause := [[(-1,[13, 367]), (1,[36, 137]), (-1,[37, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.plucker ⟨4,0,2,5,1⟩
def clause : Clause := [[(-1,[24, 145]), (1,[45, 124]), (-1,[14, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.plucker ⟨1,0,3,4,7⟩
def clause : Clause := [[(-1,[13, 147]), (-1,[14, 137]), (1,[17, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.plucker ⟨6,2,3,4,5⟩
def clause : Clause := [[(1,[236, 456]), (-1,[246, 356]), (-1,[256, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.plucker ⟨7,2,3,4,1⟩
def clause : Clause := [[(-1,[237, 147]), (-1,[247, 137]), (1,[127, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.six 2 5 3 1 6 7
def clause : Clause := [[(-1,[136, 257]), (1,[167, 235]), (-1,[367, 125]), (-1,[137, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.six 7 9 2 4 5 6
def clause : Clause := [[(-1,[245, 679]), (1,[456, 279]), (-1,[256, 479]), (-1,[246, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(-1,[245]), (-1,[257]), (1,[247]), (1,[457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C53

namespace C54
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨6,2,4,5,9⟩
def clause : Clause := [[(-1,[246, 569]), (-1,[256, 469]), (1,[269, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨7,2,4,1,9⟩
def clause : Clause := [[(-1,[247, 179]), (1,[127, 479]), (-1,[279, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨7,2,4,6,9⟩
def clause : Clause := [[(-1,[247, 679]), (-1,[267, 479]), (1,[279, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 5 6 0 2 4 1
def clause : Clause := [[(-1,[24, 156]), (1,[124, 56]), (-1,[14, 256]), (-1,[12, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨1,0,3,7,9⟩
def clause : Clause := [[(-1,[13, 179]), (1,[17, 139]), (-1,[19, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨6,2,3,4,7⟩
def clause : Clause := [[(1,[236, 467]), (-1,[246, 367]), (-1,[267, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 2 6 0 4 5 1
def clause : Clause := [[(1,[45, 126]), (-1,[145, 26]), (-1,[15, 246]), (-1,[14, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 1 7 2 4 5 9
def clause : Clause := [[(-1,[245, 179]), (-1,[459, 127]), (-1,[259, 147]), (1,[249, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.affine (2,3,1,7)
def clause : Clause := [[(1,[123]), (-1,[127]), (-1,[237]), (1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨6,0,2,4,7⟩
def clause : Clause := [[(1,[26, 467]), (-1,[46, 267]), (-1,[67, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.affine (2,4,5,1)
def clause : Clause := [[(-1,[245]), (-1,[125]), (1,[124]), (1,[145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨2,0,4,5,1⟩
def clause : Clause := [[(-1,[24, 125]), (1,[25, 124]), (-1,[12, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨4,2,5,1,9⟩
def clause : Clause := [[(-1,[245, 149]), (-1,[124, 459]), (1,[249, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨6,3,5,1,7⟩
def clause : Clause := [[(1,[356, 167]), (-1,[136, 567]), (-1,[367, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨7,0,2,4,5⟩
def clause : Clause := [[(-1,[27, 457]), (1,[47, 257]), (-1,[57, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨7,0,3,4,1⟩
def clause : Clause := [[(-1,[37, 147]), (-1,[47, 137]), (1,[17, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨7,2,3,4,6⟩
def clause : Clause := [[(1,[237, 467]), (-1,[247, 367]), (-1,[267, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 2 5 3 4 6 7
def clause : Clause := [[(-1,[346, 257]), (1,[467, 235]), (-1,[367, 245]), (-1,[347, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 2 6 4 5 7 9
def clause : Clause := [[(1,[457, 269]), (-1,[579, 246]), (-1,[479, 256]), (-1,[459, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (1,[257, 14]), (-1,[57, 124]), (-1,[27, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 4 1 2 3 5 7
def clause : Clause := [[(-1,[235, 147]), (1,[357, 124]), (-1,[257, 134]), (-1,[237, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 4 6 0 3 5 7
def clause : Clause := [[(1,[35, 467]), (-1,[357, 46]), (-1,[57, 346]), (-1,[37, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨4,2,5,6,9⟩
def clause : Clause := [[(-1,[245, 469]), (-1,[246, 459]), (1,[249, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨6,0,4,5,7⟩
def clause : Clause := [[(-1,[46, 567]), (1,[56, 467]), (-1,[67, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,2,0,1,7) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,4,7) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C28.terms (by simpa [C28.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C29.terms (by
      have h := p.upper_area.1
      norm_num [C29.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C30.terms (by
      have h := p.upper_area.2
      norm_num [C30.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    signed_clause hs C78.terms (by simpa [C78.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [2, 35, 30], ⟨347, false, (100899/200000)⟩⟩, ⟨.polynomial 1, [2, 36, 28], ⟨357, false, (100899/200000)⟩⟩, ⟨.polynomial 2, [70, 61, 68, 66, 21], ⟨13, true, (118383/1000000)⟩⟩, ⟨.polynomial 3, [71, 50, 69, 55, 23], ⟨123, true, (112303/1000000)⟩⟩, ⟨.polynomial 4, [42, 38, 41, 40, 4], ⟨356, true, (147653/1000000)⟩⟩, ⟨.polynomial 5, [50, 34, 49, 35, 11], ⟨479, true, (103239/1000000)⟩⟩, ⟨.polynomial 6, [70, 33, 64, 44, 19], ⟨357, true, (177873/1000000)⟩⟩, ⟨.polynomial 7, [73, 36, 63, 54, 22], ⟨129, true, (243/2500)⟩⟩]
def state0 : List Endpoint := [⟨129, true, (243/2500)⟩, ⟨357, true, (177873/1000000)⟩, ⟨479, true, (103239/1000000)⟩, ⟨356, true, (147653/1000000)⟩, ⟨123, true, (112303/1000000)⟩, ⟨13, true, (118383/1000000)⟩, ⟨357, false, (100899/200000)⟩, ⟨347, false, (100899/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [4, 38, 55, 43, 10], ⟨127, true, (9313/40000)⟩⟩, ⟨.polynomial 9, [47, 39, 44, 42, 11], ⟨157, true, (2259/20000)⟩⟩, ⟨.polynomial 10, [72, 0, 68, 45, 8], ⟨17, true, (14237/125000)⟩⟩, ⟨.polynomial 11, [55, 37, 3, 42, 15], ⟨149, true, (97719/1000000)⟩⟩, ⟨.polynomial 12, [42, 80, 47, 79, 51, 78, 14], ⟨27, true, (123761/1000000)⟩⟩, ⟨.polynomial 13, [53, 71, 43, 77, 48, 74, 26], ⟨347, true, (31819/125000)⟩⟩, ⟨.polynomial 13, [54, 72, 44, 78, 49, 75, 13], ⟨15, true, (333009/1000000)⟩⟩, ⟨.polynomial 14, [55, 57, 45, 66, 50, 61, 14], ⟨126, true, (196509/1000000)⟩⟩]
def state1 : List Endpoint := [⟨126, true, (196509/1000000)⟩, ⟨15, true, (333009/1000000)⟩, ⟨347, true, (31819/125000)⟩, ⟨27, true, (123761/1000000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨17, true, (14237/125000)⟩, ⟨157, true, (2259/20000)⟩, ⟨127, true, (9313/40000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [77, 51, 48, 13, 74, 56, 17], ⟨47, true, (28787/200000)⟩⟩, ⟨.polynomial 16, [64, 51, 47, 68, 62, 53, 20], ⟨346, true, (41831/200000)⟩⟩, ⟨.polynomial 17, [66, 52, 61, 4, 64, 11, 25], ⟨456, true, (112147/1000000)⟩⟩, ⟨.polynomial 18, [83, 49, 77, 59, 81, 52, 34], ⟨357, true, (201667/1000000)⟩⟩, ⟨.polynomial 19, [87, 10, 67, 78, 86, 52, 35], ⟨257, true, (139051/1000000)⟩⟩, ⟨.polynomial 20, [68, 42, 9, 63, 13, 49, 26], ⟨167, true, (47159/500000)⟩⟩, ⟨.polynomial 21, [63, 0, 55, 56, 62, 47, 23], ⟨467, true, (100031/1000000)⟩⟩, ⟨.polynomial 22, [69, 66, 4], ⟨245, true, (298147/1000000)⟩⟩]
def state2 : List Endpoint := [⟨245, true, (298147/1000000)⟩, ⟨467, true, (100031/1000000)⟩, ⟨167, true, (47159/500000)⟩, ⟨257, true, (139051/1000000)⟩, ⟨357, true, (201667/1000000)⟩, ⟨456, true, (112147/1000000)⟩, ⟨346, true, (41831/200000)⟩, ⟨47, true, (28787/200000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [30, 15, 54], ⟨247, false, (55067/100000)⟩⟩, ⟨.polynomial 24, [61, 59, 3], ⟨137, true, (140159/500000)⟩⟩, ⟨.polynomial 25, [3, 20, 47], ⟨469, true, (29627/100000)⟩⟩, ⟨.polynomial 26, [77, 27], ⟨123, true, (14381/100000)⟩⟩, ⟨.polynomial 27, [78, 3], ⟨234, true, (128817/1000000)⟩⟩, ⟨.polynomial 28, [14], ⟨13, true, (333009/1000000)⟩⟩, ⟨.polynomial 29, [70], ⟨145, false, (153/500)⟩⟩, ⟨.polynomial 30, [69], ⟨345, false, (153/500)⟩⟩]
def state3 : List Endpoint := [⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (333009/1000000)⟩, ⟨234, true, (128817/1000000)⟩, ⟨123, true, (14381/100000)⟩, ⟨469, true, (29627/100000)⟩, ⟨137, true, (140159/500000)⟩, ⟨247, false, (55067/100000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [49, 14, 92, 95, 90, 12, 64], ⟨567, true, (21069/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 0,8, true⟩, [48, 63, 22, 16, 47, 44], ⟨78, false, (659989/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [49, 64, 23, 17, 91, 65, 60], ⟨579, true, (28993/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [48, 25, 24, 93, 102, 11, 82], ⟨247, true, (170391/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [49, 26, 25, 94, 101, 79, 20], ⟨267, true, (21517/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [49, 2, 90, 95, 97, 18, 10], ⟨467, true, (124341/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [4, 60, 92, 93, 106, 88, 87], ⟨236, true, (119209/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [48, 34, 82, 0, 26, 101, 97], ⟨67, true, (30501/250000)⟩⟩]
def state4 : List Endpoint := [⟨67, true, (30501/250000)⟩, ⟨236, true, (119209/1000000)⟩, ⟨467, true, (124341/1000000)⟩, ⟨267, true, (21517/200000)⟩, ⟨247, true, (170391/500000)⟩, ⟨579, true, (28993/250000)⟩, ⟨78, false, (659989/1000000)⟩, ⟨567, true, (21069/200000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨67, true, (30501/250000)⟩, ⟨236, true, (119209/1000000)⟩, ⟨467, true, (124341/1000000)⟩, ⟨267, true, (21517/200000)⟩, ⟨247, true, (170391/500000)⟩, ⟨567, true, (21069/200000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (333009/1000000)⟩, ⟨234, true, (128817/1000000)⟩, ⟨123, true, (14381/100000)⟩, ⟨137, true, (140159/500000)⟩, ⟨245, true, (298147/1000000)⟩, ⟨167, true, (47159/500000)⟩, ⟨257, true, (139051/1000000)⟩, ⟨357, true, (201667/1000000)⟩, ⟨346, true, (41831/200000)⟩, ⟨47, true, (28787/200000)⟩, ⟨15, true, (333009/1000000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨127, true, (9313/40000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨237, false, (29616111/50200000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (25786709301/31500500000)⟩, ⟨12, false, (49177611/125500000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨35, true, (568309/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 14, 16, 18, 19, 20, 22, 23, 25, 28, 31, 41, 42, 44, 45, 46, 47, 48, 49, 50, 53, 55, 56, 57, 58, 61, 63, 64, 66, 70, 71, 72, 73, 74, 76, 78, 80, 81, 83, 84, 86, 87, 96, 98, 100, 102, 104, 106, 107, 108] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(2,3,7), 6, 4,5, false⟩, [26, 43, 3, 1, 12, 47, 41], ⟨456, true, (130901/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,1, false⟩, [27, 44, 4, 2, 52, 47, 40], ⟨146, true, (297337/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,3, true⟩, [27, 41, 22, 6, 31, 29], ⟨237, false, (294981/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [28, 42, 23, 7, 28], ⟨127, false, (442713/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [29, 43, 24, 8, 13, 50], ⟨347, true, (35437/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [30, 44, 25, 9, 15, 27], ⟨137, false, (213727/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,1, true⟩, [31, 45, 26, 10, 31], ⟨147, false, (37861/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [32, 46, 27, 11, 56, 26], ⟨479, true, (111629/1000000)⟩⟩]
def state5 : List Endpoint := [⟨479, true, (111629/1000000)⟩, ⟨147, false, (37861/125000)⟩, ⟨137, false, (213727/500000)⟩, ⟨347, true, (35437/125000)⟩, ⟨127, false, (442713/1000000)⟩, ⟨237, false, (294981/500000)⟩, ⟨146, true, (297337/1000000)⟩, ⟨456, true, (130901/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [30, 6, 52, 24, 67, 66, 65], ⟨26, true, (22547/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [31, 7, 53, 25, 15, 16], ⟨456, false, (273533/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [32, 49, 21, 5, 69, 68, 67], ⟨27, true, (76243/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,4, true⟩, [33, 50, 22, 6, 20, 36], ⟨247, false, (122377/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [34, 51, 23, 7, 22, 63], ⟨127, true, (59303/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,4, true⟩, [35, 52, 24, 8, 35], ⟨347, false, (503177/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [36, 53, 25, 9, 20, 21], ⟨457, false, (26017/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [37, 54, 26, 10, 60, 57], ⟨157, true, (22627/200000)⟩⟩]
def state6 : List Endpoint := [⟨157, true, (22627/200000)⟩, ⟨457, false, (26017/125000)⟩, ⟨347, false, (503177/1000000)⟩, ⟨127, true, (59303/250000)⟩, ⟨247, false, (122377/250000)⟩, ⟨27, true, (76243/500000)⟩, ⟨456, false, (273533/1000000)⟩, ⟨26, true, (22547/200000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [37, 0, 27, 31, 24, 34], ⟨17, true, (29897/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,3, false⟩, [11, 30, 60, 61, 25, 72], ⟨36, true, (133153/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [12, 31, 61, 62, 64, 13], ⟨346, true, (212671/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [13, 32, 62, 63, 64, 34], ⟨356, true, (194867/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [14, 33, 63, 64, 42, 13], ⟨146, false, (561/1000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [0, 34, 23, 60, 61, 59, 58], ⟨579, true, (61917/500000)⟩⟩, ⟨.polynomial 31, [13, 76, 72], ⟨24, true, (59747/200000)⟩⟩, ⟨.polynomial 32, [5, 23, 66], ⟨37, true, (348157/1000000)⟩⟩]
def state7 : List Endpoint := [⟨37, true, (348157/1000000)⟩, ⟨24, true, (59747/200000)⟩, ⟨579, true, (61917/500000)⟩, ⟨146, false, (561/1000)⟩, ⟨356, true, (194867/1000000)⟩, ⟨346, true, (212671/1000000)⟩, ⟨36, true, (133153/1000000)⟩, ⟨17, true, (29897/200000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 33, [41, 7, 63], ⟨14, true, (19321/50000)⟩⟩, ⟨.polynomial 34, [26, 73, 5], ⟨235, true, (101769/250000)⟩⟩, ⟨.polynomial 35, [27, 29, 69], ⟨237, true, (159897/500000)⟩⟩, ⟨.polynomial 36, [77, 75, 26], ⟨245, true, (316901/1000000)⟩⟩, ⟨.polynomial 37, [42, 15, 12], ⟨125, true, (244699/500000)⟩⟩, ⟨.polynomial 38, [34, 7, 64], ⟨569, true, (322179/1000000)⟩⟩, ⟨.polynomial 39, [89, 75, 38, 4, 62], ⟨123, true, (114149/500000)⟩⟩, ⟨.polynomial 40, [39, 74, 7, 75, 25], ⟨36, true, (148199/1000000)⟩⟩]
def state8 : List Endpoint := [⟨36, true, (148199/1000000)⟩, ⟨123, true, (114149/500000)⟩, ⟨569, true, (322179/1000000)⟩, ⟨125, true, (244699/500000)⟩, ⟨245, true, (316901/1000000)⟩, ⟨237, true, (159897/500000)⟩, ⟨235, true, (101769/250000)⟩, ⟨14, true, (19321/50000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 41, [9, 74, 7, 4, 57], ⟨45, true, (90903/500000)⟩⟩, ⟨.polynomial 7, [90, 52, 85, 84, 64], ⟨129, true, (97783/1000000)⟩⟩, ⟨.polynomial 42, [42, 73, 9, 45, 56], ⟨17, true, (158917/1000000)⟩⟩, ⟨.polynomial 43, [85, 15, 83, 16, 25], ⟨236, true, (138561/1000000)⟩⟩, ⟨.polynomial 44, [9, 75, 40, 47, 22], ⟨127, true, (124477/500000)⟩⟩, ⟨.polynomial 11, [86, 75, 3, 77, 60], ⟨149, true, (97791/1000000)⟩⟩, ⟨.polynomial 45, [82, 52, 81, 9, 49, 86, 66], ⟨167, true, (112239/1000000)⟩⟩, ⟨.polynomial 14, [85, 42, 78, 3, 50, 89, 25], ⟨126, true, (56451/250000)⟩⟩]
def state9 : List Endpoint := [⟨126, true, (56451/250000)⟩, ⟨167, true, (112239/1000000)⟩, ⟨149, true, (97791/1000000)⟩, ⟨127, true, (124477/500000)⟩, ⟨236, true, (138561/1000000)⟩, ⟨17, true, (158917/1000000)⟩, ⟨129, true, (97783/1000000)⟩, ⟨45, true, (90903/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨126, true, (56451/250000)⟩, ⟨167, true, (112239/1000000)⟩, ⟨149, true, (97791/1000000)⟩, ⟨127, true, (124477/500000)⟩, ⟨236, true, (138561/1000000)⟩, ⟨17, true, (158917/1000000)⟩, ⟨129, true, (97783/1000000)⟩, ⟨45, true, (90903/500000)⟩, ⟨36, true, (148199/1000000)⟩, ⟨123, true, (114149/500000)⟩, ⟨569, true, (322179/1000000)⟩, ⟨245, true, (316901/1000000)⟩, ⟨37, true, (348157/1000000)⟩, ⟨24, true, (59747/200000)⟩, ⟨579, true, (61917/500000)⟩, ⟨356, true, (194867/1000000)⟩, ⟨157, true, (22627/200000)⟩, ⟨457, false, (26017/125000)⟩, ⟨247, false, (122377/250000)⟩, ⟨27, true, (76243/500000)⟩, ⟨456, false, (273533/1000000)⟩, ⟨26, true, (22547/200000)⟩, ⟨479, true, (111629/1000000)⟩, ⟨127, false, (442713/1000000)⟩, ⟨237, false, (294981/500000)⟩, ⟨456, true, (130901/1000000)⟩, ⟨67, true, (30501/250000)⟩, ⟨467, true, (124341/1000000)⟩, ⟨247, true, (170391/500000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (333009/1000000)⟩, ⟨137, true, (140159/500000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (25786709301/31500500000)⟩, ⟨12, false, (49177611/125500000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (568309/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 16, 17, 18, 20, 24, 25, 28, 29, 30, 31, 32, 36, 37, 39, 40, 42, 44, 46, 47, 48, 51, 61, 62, 63, 64, 65, 68, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 99] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.polynomial 15, [7, 32, 49, 31, 61, 54, 33], ⟨47, true, (33423/200000)⟩⟩, ⟨.polynomial 16, [60, 52, 48, 5, 29, 53, 24], ⟨346, true, (123241/500000)⟩⟩, ⟨.polynomial 18, [65, 49, 63, 56, 14, 52, 42], ⟨357, true, (21301/100000)⟩⟩, ⟨.polynomial 19, [16, 19, 62, 64, 67, 52, 43], ⟨257, true, (28417/200000)⟩⟩, ⟨.polynomial 46, [15, 48, 60, 26, 62, 18, 24], ⟨279, true, (187801/1000000)⟩⟩, ⟨.polynomial 47, [13, 31, 56], ⟨37, true, (363203/1000000)⟩⟩, ⟨.polynomial 48, [5, 11, 53], ⟨14, true, (52379/125000)⟩⟩, ⟨.polynomial 49, [68, 12, 23], ⟨15, true, (91263/250000)⟩⟩]
def state10 : List Endpoint := [⟨15, true, (91263/250000)⟩, ⟨14, true, (52379/125000)⟩, ⟨37, true, (363203/1000000)⟩, ⟨279, true, (187801/1000000)⟩, ⟨257, true, (28417/200000)⟩, ⟨357, true, (21301/100000)⟩, ⟨346, true, (123241/500000)⟩, ⟨47, true, (33423/200000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 50, [12, 64, 23], ⟨235, true, (106607/250000)⟩⟩, ⟨.polynomial 51, [27, 5, 26], ⟨245, false, (555559/1000000)⟩⟩, ⟨.polynomial 24, [62, 61, 11], ⟨137, true, (298239/1000000)⟩⟩, ⟨.polynomial 52, [58, 38, 12], ⟨146, true, (16479/50000)⟩⟩, ⟨.polynomial 53, [3, 2], ⟨234, true, (6089/31250)⟩⟩, ⟨.polynomial 28, [5], ⟨13, true, (91263/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [56, 12, 76, 22, 75, 11, 63], ⟨567, true, (106633/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [54, 31, 20, 76, 28, 26, 74], ⟨247, true, (179403/500000)⟩⟩]
def state11 : List Endpoint := [⟨247, true, (179403/500000)⟩, ⟨567, true, (106633/1000000)⟩, ⟨13, true, (91263/250000)⟩, ⟨234, true, (6089/31250)⟩, ⟨146, true, (16479/50000)⟩, ⟨137, true, (298239/1000000)⟩, ⟨245, false, (555559/1000000)⟩, ⟨235, true, (106607/250000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [55, 32, 21, 77, 37, 72, 16], ⟨267, true, (14387/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [56, 33, 22, 78, 79, 42, 5], ⟨467, true, (67731/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [56, 33, 74, 22, 37, 12, 79], ⟨67, true, (70883/500000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,5, false⟩, [43, 70, 2, 23, 30, 74, 68], ⟨456, true, (67123/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [57, 8, 20, 78, 56, 26], ⟨269, false, (443539/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [58, 68, 24, 5, 58], ⟨127, false, (424689/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [59, 69, 25, 6, 9, 76], ⟨347, true, (304773/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [60, 70, 26, 7, 32, 57], ⟨137, false, (80093/200000)⟩⟩]
def state12 : List Endpoint := [⟨137, false, (80093/200000)⟩, ⟨347, true, (304773/1000000)⟩, ⟨127, false, (424689/1000000)⟩, ⟨269, false, (443539/1000000)⟩, ⟨456, true, (67123/500000)⟩, ⟨67, true, (70883/500000)⟩, ⟨467, true, (67731/500000)⟩, ⟨267, true, (14387/125000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 4,1, true⟩, [61, 71, 27, 8, 61], ⟨147, false, (53747/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [62, 72, 28, 9, 82, 27], ⟨479, true, (28417/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [60, 14, 78, 24, 91, 39, 90], ⟨26, true, (114829/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [61, 74, 16, 4, 92, 40, 91], ⟨27, true, (40751/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [62, 75, 17, 5, 14, 21], ⟨17, true, (36263/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,4, true⟩, [63, 76, 18, 6, 16, 66], ⟨247, false, (464581/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [64, 77, 19, 7, 39, 89], ⟨127, true, (130183/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,4, true⟩, [65, 78, 20, 8, 65], ⟨347, false, (60657/125000)⟩⟩]
def state13 : List Endpoint := [⟨347, false, (60657/125000)⟩, ⟨127, true, (130183/500000)⟩, ⟨247, false, (464581/1000000)⟩, ⟨17, true, (36263/200000)⟩, ⟨27, true, (40751/250000)⟩, ⟨26, true, (114829/1000000)⟩, ⟨479, true, (28417/250000)⟩, ⟨147, false, (53747/200000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨347, false, (60657/125000)⟩, ⟨127, true, (130183/500000)⟩, ⟨247, false, (464581/1000000)⟩, ⟨17, true, (36263/200000)⟩, ⟨27, true, (40751/250000)⟩, ⟨26, true, (114829/1000000)⟩, ⟨479, true, (28417/250000)⟩, ⟨147, false, (53747/200000)⟩, ⟨137, false, (80093/200000)⟩, ⟨347, true, (304773/1000000)⟩, ⟨127, false, (424689/1000000)⟩, ⟨269, false, (443539/1000000)⟩, ⟨456, true, (67123/500000)⟩, ⟨67, true, (70883/500000)⟩, ⟨467, true, (67731/500000)⟩, ⟨267, true, (14387/125000)⟩, ⟨247, true, (179403/500000)⟩, ⟨567, true, (106633/1000000)⟩, ⟨13, true, (91263/250000)⟩, ⟨137, true, (298239/1000000)⟩, ⟨37, true, (363203/1000000)⟩, ⟨279, true, (187801/1000000)⟩, ⟨257, true, (28417/200000)⟩, ⟨357, true, (21301/100000)⟩, ⟨346, true, (123241/500000)⟩, ⟨47, true, (33423/200000)⟩, ⟨167, true, (112239/1000000)⟩, ⟨149, true, (97791/1000000)⟩, ⟨236, true, (138561/1000000)⟩, ⟨569, true, (322179/1000000)⟩, ⟨456, false, (273533/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (25786709301/31500500000)⟩, ⟨12, false, (49177611/125500000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (568309/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 26, 27, 28, 29, 30, 31, 33, 34, 36, 42, 52, 61, 62, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 88, 89, 90, 92, 93, 94, 95, 96, 97] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [34, 47, 19, 9, 31, 32], ⟨457, false, (5047/25000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [35, 48, 20, 10, 54, 51], ⟨157, true, (115661/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,3, false⟩, [10, 28, 53, 54, 20, 22], ⟨36, true, (84561/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [11, 29, 54, 55, 56, 26], ⟨356, true, (105317/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [12, 30, 55, 56, 38, 11], ⟨146, false, (265903/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,7, true⟩, [13, 31, 56, 57, 5, 52], ⟨467, false, (238277/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [1, 32, 20, 53, 54, 52, 35], ⟨579, true, (133077/1000000)⟩⟩, ⟨.polynomial 31, [12, 66, 63], ⟨24, true, (300829/1000000)⟩⟩]
def state14 : List Endpoint := [⟨24, true, (300829/1000000)⟩, ⟨579, true, (133077/1000000)⟩, ⟨467, false, (238277/1000000)⟩, ⟨146, false, (265903/500000)⟩, ⟨356, true, (105317/500000)⟩, ⟨36, true, (84561/500000)⟩, ⟨157, true, (115661/1000000)⟩, ⟨457, false, (5047/25000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 32, [5, 21, 59], ⟨37, true, (25243/62500)⟩⟩, ⟨.polynomial 33, [34, 12, 56], ⟨14, true, (44143/100000)⟩⟩, ⟨.polynomial 34, [38, 64, 6], ⟨235, true, (88439/200000)⟩⟩, ⟨.polynomial 35, [39, 26, 62], ⟨237, true, (346657/1000000)⟩⟩, ⟨.polynomial 36, [68, 66, 24], ⟨245, true, (160123/500000)⟩⟩, ⟨.polynomial 54, [29, 14, 60], ⟨124, true, (178043/250000)⟩⟩, ⟨.polynomial 37, [36, 15, 12], ⟨125, true, (16191/31250)⟩⟩, ⟨.polynomial 0, [24, 34, 62], ⟨134, true, (174003/250000)⟩⟩]
def state15 : List Endpoint := [⟨134, true, (174003/250000)⟩, ⟨125, true, (16191/31250)⟩, ⟨124, true, (178043/250000)⟩, ⟨245, true, (160123/500000)⟩, ⟨237, true, (346657/1000000)⟩, ⟨235, true, (88439/200000)⟩, ⟨14, true, (44143/100000)⟩, ⟨37, true, (25243/62500)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 55, [30, 22, 60], ⟨469, true, (34213/100000)⟩⟩, ⟨.polynomial 56, [15, 34, 43], ⟨156, true, (334533/1000000)⟩⟩, ⟨.polynomial 38, [35, 11, 62], ⟨569, true, (33271/100000)⟩⟩, ⟨.polynomial 39, [81, 72, 37, 8, 60], ⟨123, true, (128903/500000)⟩⟩, ⟨.polynomial 40, [38, 71, 11, 72, 28], ⟨36, true, (17857/100000)⟩⟩, ⟨.polynomial 41, [13, 71, 11, 8, 58], ⟨45, true, (8147/40000)⟩⟩, ⟨.polynomial 7, [83, 49, 79, 8, 62], ⟨129, true, (25009/250000)⟩⟩, ⟨.polynomial 42, [41, 70, 13, 42, 57], ⟨17, true, (23617/125000)⟩⟩]
def state16 : List Endpoint := [⟨17, true, (23617/125000)⟩, ⟨129, true, (25009/250000)⟩, ⟨45, true, (8147/40000)⟩, ⟨36, true, (17857/100000)⟩, ⟨123, true, (128903/500000)⟩, ⟨569, true, (33271/100000)⟩, ⟨156, true, (334533/1000000)⟩, ⟨469, true, (34213/100000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 43, [80, 20, 78, 48, 54], ⟨236, true, (155417/1000000)⟩⟩, ⟨.polynomial 57, [81, 6, 79, 8, 36], ⟨456, true, (70749/500000)⟩⟩, ⟨.polynomial 44, [14, 73, 42, 45, 26], ⟨127, true, (286959/1000000)⟩⟩, ⟨.polynomial 44, [15, 74, 43, 46, 37], ⟨347, true, (81971/250000)⟩⟩, ⟨.polynomial 58, [44, 73, 49, 75, 38], ⟨479, true, (59849/500000)⟩⟩, ⟨.polynomial 59, [45, 73, 44, 0, 23], ⟨279, true, (9893/50000)⟩⟩, ⟨.polynomial 11, [85, 76, 7, 78, 65], ⟨149, true, (98069/1000000)⟩⟩, ⟨.polynomial 45, [83, 53, 82, 16, 50, 85, 69], ⟨167, true, (59187/500000)⟩⟩]
def state17 : List Endpoint := [⟨167, true, (59187/500000)⟩, ⟨149, true, (98069/1000000)⟩, ⟨279, true, (9893/50000)⟩, ⟨479, true, (59849/500000)⟩, ⟨347, true, (81971/250000)⟩, ⟨127, true, (286959/1000000)⟩, ⟨456, true, (70749/500000)⟩, ⟨236, true, (155417/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨167, true, (59187/500000)⟩, ⟨149, true, (98069/1000000)⟩, ⟨279, true, (9893/50000)⟩, ⟨479, true, (59849/500000)⟩, ⟨347, true, (81971/250000)⟩, ⟨127, true, (286959/1000000)⟩, ⟨456, true, (70749/500000)⟩, ⟨236, true, (155417/1000000)⟩, ⟨17, true, (23617/125000)⟩, ⟨129, true, (25009/250000)⟩, ⟨45, true, (8147/40000)⟩, ⟨36, true, (17857/100000)⟩, ⟨123, true, (128903/500000)⟩, ⟨569, true, (33271/100000)⟩, ⟨156, true, (334533/1000000)⟩, ⟨134, true, (174003/250000)⟩, ⟨124, true, (178043/250000)⟩, ⟨14, true, (44143/100000)⟩, ⟨37, true, (25243/62500)⟩, ⟨24, true, (300829/1000000)⟩, ⟨356, true, (105317/500000)⟩, ⟨157, true, (115661/1000000)⟩, ⟨457, false, (5047/25000)⟩, ⟨347, false, (60657/125000)⟩, ⟨247, false, (464581/1000000)⟩, ⟨27, true, (40751/250000)⟩, ⟨26, true, (114829/1000000)⟩, ⟨127, false, (424689/1000000)⟩, ⟨67, true, (70883/500000)⟩, ⟨467, true, (67731/500000)⟩, ⟨267, true, (14387/125000)⟩, ⟨247, true, (179403/500000)⟩, ⟨13, true, (91263/250000)⟩, ⟨137, true, (298239/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (25786709301/31500500000)⟩, ⟨12, false, (49177611/125500000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (568309/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 18, 22, 23, 24, 28, 30, 31, 32, 34, 36, 37, 42, 45, 46, 47, 48, 50, 51, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 14, [15, 30, 47, 7, 33, 55, 23], ⟨126, true, (63007/250000)⟩⟩, ⟨.polynomial 15, [11, 34, 50, 33, 58, 16, 35], ⟨47, true, (90943/500000)⟩⟩, ⟨.polynomial 16, [18, 53, 49, 9, 33, 54, 29], ⟨346, true, (3357/12500)⟩⟩, ⟨.polynomial 18, [62, 50, 60, 18, 21, 53, 43], ⟨357, true, (222399/1000000)⟩⟩, ⟨.polynomial 60, [23, 18, 21, 58, 64, 10, 41], ⟨56, true, (176669/1000000)⟩⟩, ⟨.polynomial 19, [24, 26, 21, 62, 65, 54, 45], ⟨257, true, (145653/1000000)⟩⟩, ⟨.polynomial 47, [17, 34, 57], ⟨37, true, (51667/125000)⟩⟩, ⟨.polynomial 48, [5, 15, 54], ⟨14, true, (231911/500000)⟩⟩]
def state18 : List Endpoint := [⟨14, true, (231911/500000)⟩, ⟨37, true, (51667/125000)⟩, ⟨257, true, (145653/1000000)⟩, ⟨56, true, (176669/1000000)⟩, ⟨357, true, (222399/1000000)⟩, ⟨346, true, (3357/12500)⟩, ⟨47, true, (90943/500000)⟩, ⟨126, true, (63007/250000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 49, [65, 16, 29], ⟨15, true, (397597/1000000)⟩⟩, ⟨.polynomial 50, [16, 63, 29], ⟨235, true, (459051/1000000)⟩⟩, ⟨.polynomial 22, [65, 64, 16], ⟨245, true, (163749/500000)⟩⟩, ⟨.polynomial 51, [35, 5, 33], ⟨245, false, (65101/125000)⟩⟩, ⟨.polynomial 23, [43, 17, 59], ⟨124, true, (147753/200000)⟩⟩, ⟨.polynomial 24, [65, 64, 13], ⟨137, true, (152187/500000)⟩⟩, ⟨.polynomial 52, [61, 43, 14], ⟨146, true, (86709/250000)⟩⟩, ⟨.polynomial 53, [5, 3], ⟨234, true, (56337/250000)⟩⟩]
def state19 : List Endpoint := [⟨234, true, (56337/250000)⟩, ⟨146, true, (86709/250000)⟩, ⟨137, true, (152187/500000)⟩, ⟨124, true, (147753/200000)⟩, ⟨245, false, (65101/125000)⟩, ⟨245, true, (163749/500000)⟩, ⟨235, true, (459051/1000000)⟩, ⟨15, true, (397597/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 28, [7], ⟨13, true, (397597/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [59, 14, 75, 28, 74, 13, 66], ⟨567, true, (1077/10000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [57, 39, 26, 75, 37, 7, 5], ⟨247, true, (370173/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [58, 40, 27, 76, 45, 73, 18], ⟨267, true, (59617/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [59, 41, 28, 77, 78, 26, 5], ⟨467, true, (142651/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [59, 41, 75, 28, 46, 14, 78], ⟨67, true, (76073/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,1, false⟩, [59, 7, 21, 77, 59], ⟨126, false, (436659/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [60, 8, 22, 78, 59, 32], ⟨269, false, (106511/250000)⟩⟩]
def state20 : List Endpoint := [⟨269, false, (106511/250000)⟩, ⟨126, false, (436659/1000000)⟩, ⟨67, true, (76073/500000)⟩, ⟨467, true, (142651/1000000)⟩, ⟨267, true, (59617/500000)⟩, ⟨247, true, (370173/1000000)⟩, ⟨567, true, (1077/10000)⟩, ⟨13, true, (397597/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 4,5, false⟩, [61, 9, 23, 79, 13, 74], ⟨456, true, (71349/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 0,1, false⟩, [62, 72, 30, 6, 68, 65], ⟨17, false, (198329/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [63, 73, 31, 7, 63], ⟨127, false, (206661/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [64, 74, 32, 8, 39, 62], ⟨137, false, (385967/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,1, true⟩, [65, 75, 33, 9, 65], ⟨147, false, (219363/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [64, 14, 81, 26, 90, 48, 89], ⟨26, true, (115051/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [65, 77, 16, 34, 91, 49, 90], ⟨27, true, (165171/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [66, 78, 17, 35, 14, 23], ⟨17, true, (40651/200000)⟩⟩]
def state21 : List Endpoint := [⟨17, true, (40651/200000)⟩, ⟨27, true, (165171/1000000)⟩, ⟨26, true, (115051/1000000)⟩, ⟨147, false, (219363/1000000)⟩, ⟨137, false, (385967/1000000)⟩, ⟨127, false, (206661/500000)⟩, ⟨17, false, (198329/500000)⟩, ⟨456, true, (71349/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨17, true, (40651/200000)⟩, ⟨27, true, (165171/1000000)⟩, ⟨26, true, (115051/1000000)⟩, ⟨147, false, (219363/1000000)⟩, ⟨137, false, (385967/1000000)⟩, ⟨127, false, (206661/500000)⟩, ⟨17, false, (198329/500000)⟩, ⟨456, true, (71349/500000)⟩, ⟨269, false, (106511/250000)⟩, ⟨126, false, (436659/1000000)⟩, ⟨67, true, (76073/500000)⟩, ⟨467, true, (142651/1000000)⟩, ⟨267, true, (59617/500000)⟩, ⟨247, true, (370173/1000000)⟩, ⟨567, true, (1077/10000)⟩, ⟨13, true, (397597/1000000)⟩, ⟨234, true, (56337/250000)⟩, ⟨137, true, (152187/500000)⟩, ⟨37, true, (51667/125000)⟩, ⟨257, true, (145653/1000000)⟩, ⟨56, true, (176669/1000000)⟩, ⟨357, true, (222399/1000000)⟩, ⟨346, true, (3357/12500)⟩, ⟨47, true, (90943/500000)⟩, ⟨167, true, (59187/500000)⟩, ⟨149, true, (98069/1000000)⟩, ⟨279, true, (9893/50000)⟩, ⟨479, true, (59849/500000)⟩, ⟨347, true, (81971/250000)⟩, ⟨127, true, (286959/1000000)⟩, ⟨236, true, (155417/1000000)⟩, ⟨569, true, (33271/100000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (25786709301/31500500000)⟩, ⟨12, false, (49177611/125500000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 25, 26, 27, 28, 29, 30, 32, 33, 34, 35, 36, 37, 39, 45, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 2,4, true⟩, [33, 45, 17, 28, 16, 35], ⟨247, false, (45521/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,4, true⟩, [34, 46, 18, 29, 34], ⟨347, false, (479121/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [35, 47, 19, 30, 53, 50], ⟨157, true, (4661/40000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,3, false⟩, [7, 27, 52, 53, 18, 21], ⟨36, true, (48849/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [8, 28, 53, 54, 55, 25], ⟨356, true, (220809/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [9, 29, 54, 55, 38, 8], ⟨146, false, (506963/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,7, true⟩, [10, 30, 55, 56, 4, 51], ⟨467, false, (225821/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [1, 31, 18, 52, 53, 51, 38], ⟨579, true, (136973/1000000)⟩⟩]
def state22 : List Endpoint := [⟨579, true, (136973/1000000)⟩, ⟨467, false, (225821/1000000)⟩, ⟨146, false, (506963/1000000)⟩, ⟨356, true, (220809/1000000)⟩, ⟨36, true, (48849/250000)⟩, ⟨157, true, (4661/40000)⟩, ⟨347, false, (479121/1000000)⟩, ⟨247, false, (45521/100000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 31, [10, 64, 61], ⟨24, true, (301051/1000000)⟩⟩, ⟨.polynomial 61, [5, 29, 4], ⟨35, true, (296437/500000)⟩⟩, ⟨.polynomial 32, [6, 20, 59], ⟨37, true, (220271/500000)⟩⟩, ⟨.polynomial 33, [34, 11, 56], ⟨14, true, (478141/1000000)⟩⟩, ⟨.polynomial 62, [67, 12, 9], ⟨15, true, (20639/50000)⟩⟩, ⟨.polynomial 35, [43, 25, 62], ⟨237, true, (367651/1000000)⟩⟩, ⟨.polynomial 36, [67, 66, 21], ⟨245, true, (164349/500000)⟩⟩, ⟨.polynomial 54, [28, 44, 60], ⟨124, true, (187533/250000)⟩⟩]
def state23 : List Endpoint := [⟨124, true, (187533/250000)⟩, ⟨245, true, (164349/500000)⟩, ⟨237, true, (367651/1000000)⟩, ⟨15, true, (20639/50000)⟩, ⟨14, true, (478141/1000000)⟩, ⟨37, true, (220271/500000)⟩, ⟨35, true, (296437/500000)⟩, ⟨24, true, (301051/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 63, [15, 28, 27], ⟨246, false, (7733/40000)⟩⟩, ⟨.polynomial 37, [36, 46, 14], ⟨125, true, (549137/1000000)⟩⟩, ⟨.polynomial 64, [37, 44, 10], ⟨259, true, (240243/500000)⟩⟩, ⟨.polynomial 0, [47, 36, 64], ⟨134, true, (362629/500000)⟩⟩, ⟨.polynomial 55, [31, 47, 62], ⟨469, true, (355349/1000000)⟩⟩, ⟨.polynomial 56, [18, 35, 45], ⟨156, true, (342599/1000000)⟩⟩, ⟨.polynomial 38, [36, 14, 64], ⟨569, true, (337673/1000000)⟩⟩, ⟨.polynomial 40, [38, 72, 12, 73, 27], ⟨36, true, (6311/31250)⟩⟩]
def state24 : List Endpoint := [⟨36, true, (6311/31250)⟩, ⟨569, true, (337673/1000000)⟩, ⟨156, true, (342599/1000000)⟩, ⟨469, true, (355349/1000000)⟩, ⟨134, true, (362629/500000)⟩, ⟨259, true, (240243/500000)⟩, ⟨125, true, (549137/1000000)⟩, ⟨246, false, (7733/40000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 7, [81, 49, 78, 8, 62], ⟨129, true, (104759/1000000)⟩⟩, ⟨.polynomial 42, [40, 70, 13, 42, 58], ⟨17, true, (208227/1000000)⟩⟩, ⟨.polynomial 65, [41, 69, 80, 43, 32], ⟨139, true, (164583/1000000)⟩⟩, ⟨.polynomial 66, [7, 71, 0, 75, 59], ⟨149, true, (6259/62500)⟩⟩, ⟨.polynomial 67, [81, 77, 40, 50, 21], ⟨236, true, (1801/10000)⟩⟩, ⟨.polynomial 57, [82, 6, 81, 8, 37], ⟨456, true, (151277/1000000)⟩⟩, ⟨.polynomial 44, [16, 75, 43, 47, 28], ⟨127, true, (12261/40000)⟩⟩, ⟨.polynomial 44, [17, 76, 44, 48, 36], ⟨347, true, (177661/500000)⟩⟩]
def state25 : List Endpoint := [⟨347, true, (177661/500000)⟩, ⟨127, true, (12261/40000)⟩, ⟨456, true, (151277/1000000)⟩, ⟨236, true, (1801/10000)⟩, ⟨149, true, (6259/62500)⟩, ⟨139, true, (164583/1000000)⟩, ⟨17, true, (208227/1000000)⟩, ⟨129, true, (104759/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 58, [45, 75, 58, 77, 37], ⟨479, true, (12781/100000)⟩⟩, ⟨.polynomial 59, [46, 75, 45, 0, 26], ⟨279, true, (54983/250000)⟩⟩, ⟨.polynomial 45, [84, 53, 83, 16, 51, 86, 70], ⟨167, true, (30851/250000)⟩⟩, ⟨.polynomial 68, [83, 37, 22, 88, 23, 87, 44], ⟨45, true, (22229/100000)⟩⟩, ⟨.polynomial 14, [16, 48, 81, 7, 53, 89, 34], ⟨126, true, (137263/500000)⟩⟩, ⟨.polynomial 15, [1, 54, 84, 52, 92, 17, 69], ⟨47, true, (196333/1000000)⟩⟩, ⟨.polynomial 16, [22, 87, 83, 9, 51, 88, 43], ⟨346, true, (292599/1000000)⟩⟩, ⟨.polynomial 18, [29, 84, 94, 19, 28, 87, 77], ⟨357, true, (235057/1000000)⟩⟩]
def state26 : List Endpoint := [⟨357, true, (235057/1000000)⟩, ⟨346, true, (292599/1000000)⟩, ⟨47, true, (196333/1000000)⟩, ⟨126, true, (137263/500000)⟩, ⟨45, true, (22229/100000)⟩, ⟨167, true, (30851/250000)⟩, ⟨279, true, (54983/250000)⟩, ⟨479, true, (12781/100000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨357, true, (235057/1000000)⟩, ⟨346, true, (292599/1000000)⟩, ⟨47, true, (196333/1000000)⟩, ⟨126, true, (137263/500000)⟩, ⟨167, true, (30851/250000)⟩, ⟨279, true, (54983/250000)⟩, ⟨479, true, (12781/100000)⟩, ⟨347, true, (177661/500000)⟩, ⟨127, true, (12261/40000)⟩, ⟨456, true, (151277/1000000)⟩, ⟨236, true, (1801/10000)⟩, ⟨149, true, (6259/62500)⟩, ⟨17, true, (208227/1000000)⟩, ⟨129, true, (104759/1000000)⟩, ⟨36, true, (6311/31250)⟩, ⟨569, true, (337673/1000000)⟩, ⟨156, true, (342599/1000000)⟩, ⟨259, true, (240243/500000)⟩, ⟨246, false, (7733/40000)⟩, ⟨124, true, (187533/250000)⟩, ⟨245, true, (164349/500000)⟩, ⟨237, true, (367651/1000000)⟩, ⟨14, true, (478141/1000000)⟩, ⟨24, true, (301051/1000000)⟩, ⟨356, true, (220809/1000000)⟩, ⟨157, true, (4661/40000)⟩, ⟨27, true, (165171/1000000)⟩, ⟨26, true, (115051/1000000)⟩, ⟨137, false, (385967/1000000)⟩, ⟨67, true, (76073/500000)⟩, ⟨467, true, (142651/1000000)⟩, ⟨247, true, (370173/1000000)⟩, ⟨137, true, (152187/500000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (25786709301/31500500000)⟩, ⟨12, false, (49177611/125500000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 21, 23, 24, 25, 26, 28, 31, 35, 37, 41, 42, 44, 50, 51, 53, 57, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 60, [23, 16, 22, 53, 58, 9, 36], ⟨56, true, (184457/1000000)⟩⟩, ⟨.polynomial 19, [24, 26, 20, 57, 59, 49, 40], ⟨257, true, (150721/1000000)⟩⟩, ⟨.polynomial 69, [22, 46, 49, 10, 19, 48, 37], ⟨157, true, (118381/1000000)⟩⟩, ⟨.polynomial 47, [17, 32, 53], ⟨37, true, (223549/500000)⟩⟩, ⟨.polynomial 48, [6, 16, 50], ⟨14, true, (12439/25000)⟩⟩, ⟨.polynomial 49, [61, 17, 2], ⟨15, true, (52451/125000)⟩⟩, ⟨.polynomial 70, [16, 24, 7], ⟨234, true, (139687/500000)⟩⟩, ⟨.polynomial 71, [28, 15, 35], ⟨123, true, (288209/1000000)⟩⟩]
def state27 : List Endpoint := [⟨123, true, (288209/1000000)⟩, ⟨234, true, (139687/500000)⟩, ⟨15, true, (52451/125000)⟩, ⟨14, true, (12439/25000)⟩, ⟨37, true, (223549/500000)⟩, ⟨157, true, (118381/1000000)⟩, ⟨257, true, (150721/1000000)⟩, ⟨56, true, (184457/1000000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 22, [62, 61, 17], ⟨245, true, (337277/1000000)⟩⟩, ⟨.polynomial 23, [40, 17, 55], ⟨124, true, (384849/500000)⟩⟩, ⟨.polynomial 72, [8, 18, 7], ⟨125, true, (575627/1000000)⟩⟩, ⟨.polynomial 73, [18, 43, 57], ⟨134, true, (94087/125000)⟩⟩, ⟨.polynomial 24, [63, 62, 16], ⟨137, true, (77351/250000)⟩⟩, ⟨.polynomial 52, [59, 43, 17], ⟨146, true, (71811/200000)⟩⟩, ⟨.polynomial 28, [8], ⟨13, true, (52451/125000)⟩⟩, ⟨.polynomial 29, [3], ⟨145, false, (30913/125000)⟩⟩]
def state28 : List Endpoint := [⟨145, false, (30913/125000)⟩, ⟨13, true, (52451/125000)⟩, ⟨146, true, (71811/200000)⟩, ⟨137, true, (77351/250000)⟩, ⟨134, true, (94087/125000)⟩, ⟨125, true, (575627/1000000)⟩, ⟨124, true, (384849/500000)⟩, ⟨245, true, (337277/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [57, 17, 73, 30, 72, 16, 64], ⟨567, true, (54569/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [55, 14, 29, 73, 40, 8, 7], ⟨247, true, (378517/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [56, 15, 30, 74, 45, 71, 21], ⟨267, true, (61267/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [57, 16, 31, 75, 76, 28, 5], ⟨467, true, (37219/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [57, 44, 73, 30, 46, 16, 76], ⟨67, true, (157897/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [57, 7, 24, 75, 56, 34], ⟨269, false, (103331/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 0,1, false⟩, [58, 68, 30, 4, 64, 61], ⟨17, false, (38949/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [59, 69, 31, 5, 59], ⟨127, false, (202489/500000)⟩⟩]
def state29 : List Endpoint := [⟨127, false, (202489/500000)⟩, ⟨17, false, (38949/100000)⟩, ⟨269, false, (103331/250000)⟩, ⟨67, true, (157897/1000000)⟩, ⟨467, true, (37219/250000)⟩, ⟨267, true, (61267/500000)⟩, ⟨247, true, (378517/1000000)⟩, ⟨567, true, (54569/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [60, 70, 32, 6, 16, 58], ⟨137, false, (374397/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,1, true⟩, [61, 71, 33, 7, 61], ⟨147, false, (191453/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [60, 12, 77, 27, 85, 49, 84], ⟨26, true, (4603/40000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [61, 73, 14, 34, 86, 50, 85], ⟨27, true, (83221/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [62, 74, 15, 35, 13, 23], ⟨17, true, (220161/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,4, true⟩, [63, 75, 16, 36, 22, 65], ⟨247, false, (13889/31250)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,4, true⟩, [64, 76, 17, 37, 64], ⟨347, false, (474091/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,3, false⟩, [6, 35, 81, 82, 16, 27], ⟨36, true, (215289/1000000)⟩⟩]
def state30 : List Endpoint := [⟨36, true, (215289/1000000)⟩, ⟨347, false, (474091/1000000)⟩, ⟨247, false, (13889/31250)⟩, ⟨17, true, (220161/1000000)⟩, ⟨27, true, (83221/500000)⟩, ⟨26, true, (4603/40000)⟩, ⟨147, false, (191453/1000000)⟩, ⟨137, false, (374397/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [7, 36, 82, 83, 84, 32], ⟨356, true, (230777/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [8, 37, 83, 84, 67, 7], ⟨146, false, (48861/100000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,7, true⟩, [9, 38, 84, 85, 3, 80], ⟨467, false, (107731/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [1, 39, 15, 81, 82, 80, 50], ⟨579, true, (13957/100000)⟩⟩, ⟨.polynomial 31, [9, 93, 90], ⟨24, true, (12043/40000)⟩⟩, ⟨.polynomial 61, [5, 36, 4], ⟨35, true, (630523/1000000)⟩⟩, ⟨.polynomial 32, [6, 17, 88], ⟨37, true, (233093/500000)⟩⟩, ⟨.polynomial 33, [41, 10, 85], ⟨14, true, (254747/500000)⟩⟩]
def state31 : List Endpoint := [⟨14, true, (254747/500000)⟩, ⟨37, true, (233093/500000)⟩, ⟨35, true, (630523/1000000)⟩, ⟨24, true, (12043/40000)⟩, ⟨579, true, (13957/100000)⟩, ⟨467, false, (107731/500000)⟩, ⟨146, false, (48861/100000)⟩, ⟨356, true, (230777/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨14, true, (254747/500000)⟩, ⟨37, true, (233093/500000)⟩, ⟨35, true, (630523/1000000)⟩, ⟨24, true, (12043/40000)⟩, ⟨579, true, (13957/100000)⟩, ⟨467, false, (107731/500000)⟩, ⟨356, true, (230777/1000000)⟩, ⟨347, false, (474091/1000000)⟩, ⟨247, false, (13889/31250)⟩, ⟨27, true, (83221/500000)⟩, ⟨137, false, (374397/1000000)⟩, ⟨127, false, (202489/500000)⟩, ⟨17, false, (38949/100000)⟩, ⟨269, false, (103331/250000)⟩, ⟨67, true, (157897/1000000)⟩, ⟨467, true, (37219/250000)⟩, ⟨267, true, (61267/500000)⟩, ⟨247, true, (378517/1000000)⟩, ⟨567, true, (54569/500000)⟩, ⟨145, false, (30913/125000)⟩, ⟨13, true, (52451/125000)⟩, ⟨137, true, (77351/250000)⟩, ⟨125, true, (575627/1000000)⟩, ⟨245, true, (337277/1000000)⟩, ⟨157, true, (118381/1000000)⟩, ⟨257, true, (150721/1000000)⟩, ⟨346, true, (292599/1000000)⟩, ⟨279, true, (54983/250000)⟩, ⟨479, true, (12781/100000)⟩, ⟨347, true, (177661/500000)⟩, ⟨127, true, (12261/40000)⟩, ⟨236, true, (1801/10000)⟩, ⟨149, true, (6259/62500)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (25786709301/31500500000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 7, 9, 10, 12, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 29, 31, 37, 38, 41, 45, 46, 47, 48, 50, 51, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 35, [31, 16, 49], ⟨237, true, (197817/500000)⟩⟩, ⟨.polynomial 54, [18, 31, 46], ⟨124, true, (389021/500000)⟩⟩, ⟨.polynomial 63, [10, 18, 17], ⟨246, false, (86519/500000)⟩⟩, ⟨.polynomial 64, [28, 30, 7], ⟨259, true, (510223/1000000)⟩⟩, ⟨.polynomial 0, [33, 25, 49], ⟨134, true, (378863/500000)⟩⟩, ⟨.polynomial 55, [20, 33, 47], ⟨469, true, (184843/500000)⟩⟩, ⟨.polynomial 38, [24, 10, 48], ⟨569, true, (85427/250000)⟩⟩, ⟨.polynomial 40, [27, 56, 8, 57, 17], ⟨36, true, (22003/100000)⟩⟩]
def state32 : List Endpoint := [⟨36, true, (22003/100000)⟩, ⟨569, true, (85427/250000)⟩, ⟨469, true, (184843/500000)⟩, ⟨134, true, (378863/500000)⟩, ⟨259, true, (510223/1000000)⟩, ⟨246, false, (86519/500000)⟩, ⟨124, true, (389021/500000)⟩, ⟨237, true, (197817/500000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 7, [64, 40, 61, 6, 47], ⟨129, true, (54231/500000)⟩⟩, ⟨.polynomial 42, [29, 54, 9, 30, 43], ⟨17, true, (112187/500000)⟩⟩, ⟨.polynomial 65, [30, 53, 63, 31, 22], ⟨139, true, (43517/250000)⟩⟩, ⟨.polynomial 66, [6, 55, 0, 59, 44], ⟨149, true, (4197/40000)⟩⟩, ⟨.polynomial 74, [67, 28, 26, 64, 17], ⟨26, true, (60521/500000)⟩⟩, ⟨.polynomial 67, [65, 62, 29, 39, 18], ⟨236, true, (206543/1000000)⟩⟩, ⟨.polynomial 57, [66, 7, 65, 8, 27], ⟨456, true, (160067/1000000)⟩⟩, ⟨.polynomial 44, [14, 60, 32, 36, 22], ⟨127, true, (324639/1000000)⟩⟩]
def state33 : List Endpoint := [⟨127, true, (324639/1000000)⟩, ⟨456, true, (160067/1000000)⟩, ⟨236, true, (206543/1000000)⟩, ⟨26, true, (60521/500000)⟩, ⟨149, true, (4197/40000)⟩, ⟨139, true, (43517/250000)⟩, ⟨17, true, (112187/500000)⟩, ⟨129, true, (54231/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 44, [15, 61, 33, 37, 27], ⟨347, true, (380041/1000000)⟩⟩, ⟨.polynomial 58, [34, 60, 44, 62, 28], ⟨479, true, (137429/1000000)⟩⟩, ⟨.polynomial 59, [35, 60, 34, 0, 23], ⟨279, true, (48307/200000)⟩⟩, ⟨.polynomial 45, [69, 44, 68, 41, 40, 70, 56], ⟨167, true, (127923/1000000)⟩⟩, ⟨.polynomial 14, [15, 36, 65, 6, 41, 72, 27], ⟨126, true, (297053/1000000)⟩⟩, ⟨.polynomial 16, [19, 70, 66, 7, 38, 71, 32], ⟨346, true, (12521/40000)⟩⟩, ⟨.polynomial 18, [24, 67, 76, 17, 23, 70, 61], ⟨357, true, (61981/250000)⟩⟩, ⟨.polynomial 19, [26, 47, 21, 77, 79, 70, 62], ⟨257, true, (77457/500000)⟩⟩]
def state34 : List Endpoint := [⟨257, true, (77457/500000)⟩, ⟨357, true, (61981/250000)⟩, ⟨346, true, (12521/40000)⟩, ⟨126, true, (297053/1000000)⟩, ⟨167, true, (127923/1000000)⟩, ⟨279, true, (48307/200000)⟩, ⟨479, true, (137429/1000000)⟩, ⟨347, true, (380041/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨257, true, (77457/500000)⟩, ⟨357, true, (61981/250000)⟩, ⟨346, true, (12521/40000)⟩, ⟨126, true, (297053/1000000)⟩, ⟨167, true, (127923/1000000)⟩, ⟨279, true, (48307/200000)⟩, ⟨479, true, (137429/1000000)⟩, ⟨347, true, (380041/1000000)⟩, ⟨127, true, (324639/1000000)⟩, ⟨456, true, (160067/1000000)⟩, ⟨236, true, (206543/1000000)⟩, ⟨26, true, (60521/500000)⟩, ⟨149, true, (4197/40000)⟩, ⟨17, true, (112187/500000)⟩, ⟨129, true, (54231/500000)⟩, ⟨36, true, (22003/100000)⟩, ⟨569, true, (85427/250000)⟩, ⟨259, true, (510223/1000000)⟩, ⟨246, false, (86519/500000)⟩, ⟨356, true, (230777/1000000)⟩, ⟨247, false, (13889/31250)⟩, ⟨27, true, (83221/500000)⟩, ⟨67, true, (157897/1000000)⟩, ⟨467, true, (37219/250000)⟩, ⟨247, true, (378517/1000000)⟩, ⟨145, false, (30913/125000)⟩, ⟨137, true, (77351/250000)⟩, ⟨245, true, (337277/1000000)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (25786709301/31500500000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 20, 21, 30, 32, 33, 38, 39, 41, 43, 45, 47, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 78, 79, 80, 81] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 69, [27, 37, 40, 8, 17, 39, 29], ⟨157, true, (124369/1000000)⟩⟩, ⟨.polynomial 75, [12, 48, 46], ⟨24, true, (153521/500000)⟩⟩, ⟨.polynomial 76, [17, 49, 4], ⟨34, true, (125211/200000)⟩⟩, ⟨.polynomial 47, [18, 25, 45], ⟨37, true, (470927/1000000)⟩⟩, ⟨.polynomial 49, [50, 17, 3], ⟨15, true, (441743/1000000)⟩⟩, ⟨.polynomial 70, [15, 23, 7], ⟨234, true, (34653/100000)⟩⟩, ⟨.polynomial 50, [16, 50, 25], ⟨235, true, (6629/12500)⟩⟩, ⟨.polynomial 77, [34, 37, 32], ⟨125, false, (393261/500000)⟩⟩]
def state35 : List Endpoint := [⟨125, false, (393261/500000)⟩, ⟨235, true, (6629/12500)⟩, ⟨234, true, (34653/100000)⟩, ⟨15, true, (441743/1000000)⟩, ⟨37, true, (470927/1000000)⟩, ⟨34, true, (125211/200000)⟩, ⟨24, true, (153521/500000)⟩, ⟨157, true, (124369/1000000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 22, [53, 52, 17], ⟨245, true, (346067/1000000)⟩⟩, ⟨.polynomial 23, [33, 17, 48], ⟨124, true, (199039/250000)⟩⟩, ⟨.polynomial 72, [10, 18, 9], ⟨125, true, (301961/500000)⟩⟩, ⟨.polynomial 73, [18, 37, 50], ⟨134, true, (156489/200000)⟩⟩, ⟨.polynomial 24, [55, 54, 16], ⟨137, true, (313923/1000000)⟩⟩, ⟨.polynomial 52, [52, 36, 17], ⟨146, true, (369799/1000000)⟩⟩, ⟨.polynomial 78, [8], ⟨123, true, (34653/100000)⟩⟩, ⟨.polynomial 28, [10], ⟨13, true, (441743/1000000)⟩⟩]
def state36 : List Endpoint := [⟨13, true, (441743/1000000)⟩, ⟨123, true, (34653/100000)⟩, ⟨146, true, (369799/1000000)⟩, ⟨137, true, (313923/1000000)⟩, ⟨134, true, (156489/200000)⟩, ⟨125, true, (301961/500000)⟩, ⟨124, true, (199039/250000)⟩, ⟨245, true, (346067/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [51, 18, 63, 31, 62, 17, 57], ⟨567, true, (553/5000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [49, 16, 30, 63, 15, 8, 7], ⟨247, true, (38923/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [50, 17, 31, 64, 29, 62, 21], ⟨267, true, (127037/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [51, 18, 32, 65, 66, 28, 5], ⟨467, true, (38701/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [51, 39, 64, 30, 41, 16, 66], ⟨67, true, (32437/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [51, 7, 24, 66, 50, 35], ⟨269, false, (402187/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [52, 61, 30, 4, 52], ⟨127, false, (78853/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,9, false⟩, [53, 62, 31, 5, 52, 37], ⟨279, false, (346099/1000000)⟩⟩]
def state37 : List Endpoint := [⟨279, false, (346099/1000000)⟩, ⟨127, false, (78853/200000)⟩, ⟨269, false, (402187/1000000)⟩, ⟨67, true, (32437/200000)⟩, ⟨467, true, (38701/250000)⟩, ⟨267, true, (127037/1000000)⟩, ⟨247, true, (38923/100000)⟩, ⟨567, true, (553/5000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [54, 63, 32, 6, 18, 12], ⟨347, true, (384233/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [55, 64, 33, 7, 10, 53], ⟨137, false, (44687/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,1, true⟩, [56, 65, 34, 8, 56], ⟨147, false, (81313/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,2, false⟩, [47, 7, 8, 72, 25, 48], ⟨26, true, (122589/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,5, false⟩, [57, 34, 33, 10, 19, 68], ⟨457, true, (2389/25000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [57, 68, 16, 4, 78, 27, 77], ⟨27, true, (8483/50000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,4, true⟩, [58, 69, 17, 5, 27, 63], ⟨47, false, (336977/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,4, true⟩, [59, 70, 18, 6, 25, 61], ⟨247, false, (432803/1000000)⟩⟩]
def state38 : List Endpoint := [⟨247, false, (432803/1000000)⟩, ⟨47, false, (336977/1000000)⟩, ⟨27, true, (8483/50000)⟩, ⟨457, true, (2389/25000)⟩, ⟨26, true, (122589/1000000)⟩, ⟨147, false, (81313/500000)⟩, ⟨137, false, (44687/125000)⟩, ⟨347, true, (384233/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 2,5, true⟩, [60, 71, 19, 7, 25, 23, 24], ⟨257, false, (120577/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,4, true⟩, [61, 72, 20, 8, 61], ⟨347, false, (117393/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,3, false⟩, [8, 38, 76, 77, 18, 30], ⟨36, true, (14839/62500)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [9, 39, 77, 78, 63, 8], ⟨146, false, (462773/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,7, true⟩, [10, 40, 78, 79, 2, 75], ⟨467, false, (50267/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 1,7, false⟩, [11, 41, 79, 80, 11], ⟨167, false, (21437/125000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [2, 42, 18, 77, 78, 76, 54], ⟨579, true, (7149/50000)⟩⟩, ⟨.polynomial 31, [11, 86, 84], ⟨24, true, (308589/1000000)⟩⟩]
def state39 : List Endpoint := [⟨24, true, (308589/1000000)⟩, ⟨579, true, (7149/50000)⟩, ⟨167, false, (21437/125000)⟩, ⟨467, false, (50267/250000)⟩, ⟨146, false, (462773/1000000)⟩, ⟨36, true, (14839/62500)⟩, ⟨347, false, (117393/250000)⟩, ⟨257, false, (120577/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨24, true, (308589/1000000)⟩, ⟨579, true, (7149/50000)⟩, ⟨167, false, (21437/125000)⟩, ⟨467, false, (50267/250000)⟩, ⟨36, true, (14839/62500)⟩, ⟨347, false, (117393/250000)⟩, ⟨257, false, (120577/500000)⟩, ⟨247, false, (432803/1000000)⟩, ⟨47, false, (336977/1000000)⟩, ⟨27, true, (8483/50000)⟩, ⟨457, true, (2389/25000)⟩, ⟨137, false, (44687/125000)⟩, ⟨347, true, (384233/1000000)⟩, ⟨279, false, (346099/1000000)⟩, ⟨127, false, (78853/200000)⟩, ⟨269, false, (402187/1000000)⟩, ⟨67, true, (32437/200000)⟩, ⟨467, true, (38701/250000)⟩, ⟨267, true, (127037/1000000)⟩, ⟨247, true, (38923/100000)⟩, ⟨567, true, (553/5000)⟩, ⟨13, true, (441743/1000000)⟩, ⟨137, true, (313923/1000000)⟩, ⟨125, true, (301961/500000)⟩, ⟨245, true, (346067/1000000)⟩, ⟨157, true, (124369/1000000)⟩, ⟨257, true, (77457/500000)⟩, ⟨346, true, (12521/40000)⟩, ⟨167, true, (127923/1000000)⟩, ⟨279, true, (48307/200000)⟩, ⟨479, true, (137429/1000000)⟩, ⟨127, true, (324639/1000000)⟩, ⟨236, true, (206543/1000000)⟩, ⟨149, true, (4197/40000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (25786709301/31500500000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 27, 29, 31, 39, 40, 42, 44, 45, 46, 48, 50, 52, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 82, 83, 84, 85, 86, 87, 88] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 32, [4, 16, 45], ⟨37, true, (492609/1000000)⟩⟩, ⟨.polynomial 35, [33, 19, 46], ⟨237, true, (21329/50000)⟩⟩, ⟨.polynomial 54, [21, 33, 45], ⟨124, true, (806869/1000000)⟩⟩, ⟨.polynomial 63, [10, 21, 20], ⟨246, false, (75481/500000)⟩⟩, ⟨.polynomial 64, [30, 33, 5], ⟨259, true, (539429/1000000)⟩⟩, ⟨.polynomial 0, [17, 27, 48], ⟨134, true, (197789/250000)⟩⟩, ⟨.polynomial 55, [23, 36, 47], ⟨469, true, (385233/1000000)⟩⟩, ⟨.polynomial 56, [32, 27, 35], ⟨156, true, (90723/250000)⟩⟩]
def state40 : List Endpoint := [⟨156, true, (90723/250000)⟩, ⟨469, true, (385233/1000000)⟩, ⟨134, true, (197789/250000)⟩, ⟨259, true, (539429/1000000)⟩, ⟨246, false, (75481/500000)⟩, ⟨124, true, (806869/1000000)⟩, ⟨237, true, (21329/50000)⟩, ⟨37, true, (492609/1000000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 38, [28, 9, 49], ⟨569, true, (17329/50000)⟩⟩, ⟨.polynomial 79, [9, 32, 60, 33, 44], ⟨25, true, (249343/1000000)⟩⟩, ⟨.polynomial 40, [31, 55, 9, 56, 21], ⟨36, true, (30383/125000)⟩⟩, ⟨.polynomial 80, [35, 44, 8, 55, 45], ⟨145, true, (397/3125)⟩⟩, ⟨.polynomial 74, [62, 30, 28, 60, 15], ⟨26, true, (133773/1000000)⟩⟩, ⟨.polynomial 67, [61, 58, 31, 40, 16], ⟨236, true, (240787/1000000)⟩⟩, ⟨.polynomial 57, [62, 5, 61, 7, 29], ⟨456, true, (169221/1000000)⟩⟩, ⟨.polynomial 81, [61, 35, 60, 7, 17], ⟨356, true, (4012/15625)⟩⟩]
def state41 : List Endpoint := [⟨356, true, (4012/15625)⟩, ⟨456, true, (169221/1000000)⟩, ⟨236, true, (240787/1000000)⟩, ⟨26, true, (133773/1000000)⟩, ⟨145, true, (397/3125)⟩, ⟨36, true, (30383/125000)⟩, ⟨25, true, (249343/1000000)⟩, ⟨569, true, (17329/50000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 82, [25, 26, 65, 35, 22], ⟨47, true, (108667/500000)⟩⟩, ⟨.polynomial 82, [26, 27, 66, 36, 25], ⟨257, true, (155533/1000000)⟩⟩, ⟨.polynomial 83, [17, 61, 1, 40, 23], ⟨17, true, (30357/125000)⟩⟩, ⟨.polynomial 44, [17, 62, 38, 41, 24], ⟨127, true, (344697/1000000)⟩⟩, ⟨.polynomial 44, [18, 63, 39, 42, 34], ⟨347, true, (51317/125000)⟩⟩, ⟨.polynomial 84, [40, 66, 39, 0, 24], ⟨237, true, (439411/1000000)⟩⟩, ⟨.polynomial 58, [41, 64, 51, 65, 36], ⟨479, true, (74393/500000)⟩⟩, ⟨.polynomial 59, [42, 64, 41, 0, 26], ⟨279, true, (54807/200000)⟩⟩]
def state42 : List Endpoint := [⟨279, true, (54807/200000)⟩, ⟨479, true, (74393/500000)⟩, ⟨237, true, (439411/1000000)⟩, ⟨347, true, (51317/125000)⟩, ⟨127, true, (344697/1000000)⟩, ⟨17, true, (30357/125000)⟩, ⟨257, true, (155533/1000000)⟩, ⟨47, true, (108667/500000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 85, [51, 6, 69, 48, 3, 71, 27], ⟨235, true, (592087/1000000)⟩⟩, ⟨.polynomial 45, [71, 7, 70, 48, 47, 72, 61], ⟨167, true, (13257/100000)⟩⟩, ⟨.polynomial 14, [20, 44, 69, 12, 48, 74, 31], ⟨126, true, (323899/1000000)⟩⟩, ⟨.polynomial 86, [28, 75, 4, 74, 71, 45, 42], ⟨457, true, (48421/500000)⟩⟩, ⟨.polynomial 16, [25, 73, 71, 14, 47, 74, 42], ⟨346, true, (67787/200000)⟩⟩, ⟨.polynomial 87, [19, 72, 78, 26, 38, 17, 67], ⟨257, true, (79537/500000)⟩⟩, ⟨.polynomial 88, [5, 73, 0, 24, 8, 18, 65], ⟨357, true, (270097/1000000)⟩⟩, ⟨.polynomial 89, [0, 81, 80, 2, 30, 16, 70], ⟨467, true, (159727/1000000)⟩⟩]
def state43 : List Endpoint := [⟨467, true, (159727/1000000)⟩, ⟨357, true, (270097/1000000)⟩, ⟨257, true, (79537/500000)⟩, ⟨346, true, (67787/200000)⟩, ⟨457, true, (48421/500000)⟩, ⟨126, true, (323899/1000000)⟩, ⟨167, true, (13257/100000)⟩, ⟨235, true, (592087/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨467, true, (159727/1000000)⟩, ⟨357, true, (270097/1000000)⟩, ⟨346, true, (67787/200000)⟩, ⟨457, true, (48421/500000)⟩, ⟨126, true, (323899/1000000)⟩, ⟨167, true, (13257/100000)⟩, ⟨279, true, (54807/200000)⟩, ⟨479, true, (74393/500000)⟩, ⟨347, true, (51317/125000)⟩, ⟨127, true, (344697/1000000)⟩, ⟨17, true, (30357/125000)⟩, ⟨356, true, (4012/15625)⟩, ⟨236, true, (240787/1000000)⟩, ⟨26, true, (133773/1000000)⟩, ⟨145, true, (397/3125)⟩, ⟨36, true, (30383/125000)⟩, ⟨259, true, (539429/1000000)⟩, ⟨246, false, (75481/500000)⟩, ⟨579, true, (7149/50000)⟩, ⟨247, false, (432803/1000000)⟩, ⟨27, true, (8483/50000)⟩, ⟨279, false, (346099/1000000)⟩, ⟨67, true, (32437/200000)⟩, ⟨247, true, (38923/100000)⟩, ⟨137, true, (313923/1000000)⟩, ⟨245, true, (346067/1000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (25786709301/31500500000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 3, 4, 5, 6, 8, 9, 11, 12, 13, 16, 18, 19, 20, 21, 27, 28, 33, 39, 41, 45, 48, 51, 54, 56, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 69, [25, 33, 35, 9, 16, 34, 26], ⟨157, true, (130529/1000000)⟩⟩, ⟨.polynomial 46, [26, 33, 39, 8, 40, 19, 22], ⟨456, true, (171391/1000000)⟩⟩, ⟨.polynomial 75, [15, 43, 41], ⟨24, true, (319773/1000000)⟩⟩, ⟨.polynomial 47, [18, 25, 39], ⟨37, true, (498249/1000000)⟩⟩, ⟨.polynomial 49, [44, 14, 3], ⟨15, true, (93277/200000)⟩⟩, ⟨.polynomial 70, [17, 22, 7], ⟨234, true, (10719/25000)⟩⟩, ⟨.polynomial 22, [45, 44, 4], ⟨245, true, (357391/1000000)⟩⟩, ⟨.polynomial 23, [30, 16, 41], ⟨124, true, (826927/1000000)⟩⟩]
def state44 : List Endpoint := [⟨124, true, (826927/1000000)⟩, ⟨245, true, (357391/1000000)⟩, ⟨234, true, (10719/25000)⟩, ⟨15, true, (93277/200000)⟩, ⟨37, true, (498249/1000000)⟩, ⟨24, true, (319773/1000000)⟩, ⟨456, true, (171391/1000000)⟩, ⟨157, true, (130529/1000000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 90, [31, 14, 15], ⟨249, true, (812051/1000000)⟩⟩, ⟨.polynomial 73, [17, 33, 43], ⟨134, true, (817459/1000000)⟩⟩, ⟨.polynomial 24, [47, 46, 15], ⟨137, true, (31857/100000)⟩⟩, ⟨.polynomial 52, [45, 11, 16], ⟨146, true, (385297/1000000)⟩⟩, ⟨.polynomial 25, [12, 19, 44], ⟨469, true, (401513/1000000)⟩⟩, ⟨.polynomial 78, [7], ⟨123, true, (10719/25000)⟩⟩, ⟨.polynomial 29, [28], ⟨134, false, (2728/3125)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [46, 17, 56, 30, 55, 16, 18], ⟨567, true, (5713/50000)⟩⟩]
def state45 : List Endpoint := [⟨567, true, (5713/50000)⟩, ⟨134, false, (2728/3125)⟩, ⟨123, true, (10719/25000)⟩, ⟨469, true, (401513/1000000)⟩, ⟨146, true, (385297/1000000)⟩, ⟨137, true, (31857/100000)⟩, ⟨134, true, (817459/1000000)⟩, ⟨249, true, (812051/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [45, 15, 26, 56, 13, 9, 8], ⟨247, true, (405079/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [46, 16, 27, 57, 30, 55, 21], ⟨267, true, (167/1250)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [47, 17, 28, 58, 59, 16, 6], ⟨467, true, (163033/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [47, 30, 57, 31, 39, 15, 59], ⟨67, true, (21149/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [47, 54, 29, 3, 14, 10], ⟨347, true, (52911/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [48, 55, 30, 4, 7, 6], ⟨137, false, (82849/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [41, 3, 4, 61, 13, 28], ⟨269, true, (19347/62500)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,5, false⟩, [49, 10, 0, 62, 16, 58], ⟨456, true, (10849/62500)⟩⟩]
def state46 : List Endpoint := [⟨456, true, (10849/62500)⟩, ⟨269, true, (19347/62500)⟩, ⟨137, false, (82849/250000)⟩, ⟨347, true, (52911/125000)⟩, ⟨67, true, (21149/125000)⟩, ⟨467, true, (163033/1000000)⟩, ⟨267, true, (167/1250)⟩, ⟨247, true, (405079/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨456, true, (10849/62500)⟩, ⟨137, false, (82849/250000)⟩, ⟨347, true, (52911/125000)⟩, ⟨67, true, (21149/125000)⟩, ⟨467, true, (163033/1000000)⟩, ⟨567, true, (5713/50000)⟩, ⟨134, false, (2728/3125)⟩, ⟨137, true, (31857/100000)⟩, ⟨15, true, (93277/200000)⟩, ⟨167, true, (13257/100000)⟩, ⟨479, true, (74393/500000)⟩, ⟨249, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 2, 3, 4, 5, 8, 9, 13, 19, 29, 31, 50, 54, 56, 58, 59, 60, 61, 62, 63, 64, 65] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 3,4, true⟩, [6, 14, 7, 2, 6], ⟨347, false, (46139/100000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,5, false⟩, [2, 10, 17, 18, 13, 9, 21], ⟨56, false, (227571/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,7, true⟩, [3, 11, 18, 19, 1, 16], ⟨467, false, (176331/1000000)⟩⟩, ⟨.polynomial 36, [22, 21, 3], ⟨245, true, (11237/31250)⟩⟩, ⟨.polynomial 55, [8, 14, 17], ⟨469, true, (404819/1000000)⟩⟩, ⟨.polynomial 91, [1, 0, 24, 20, 16], ⟨456, true, (35189/200000)⟩⟩, ⟨.polynomial 92, [27, 11, 9, 0, 3], ⟨56, true, (57271/250000)⟩⟩]
def state47 : List Endpoint := [⟨56, true, (57271/250000)⟩, ⟨456, true, (35189/200000)⟩, ⟨469, true, (404819/1000000)⟩, ⟨245, true, (11237/31250)⟩, ⟨467, false, (176331/1000000)⟩, ⟨56, false, (227571/1000000)⟩, ⟨347, false, (46139/100000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRppmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6))) : False := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hBEP hBFP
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
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hkept32 := retain_endpoints hstate31 retainChecked32
  have hstate32 := replayWithCorners_sound hs hx hr hkept32 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hkept35 := retain_endpoints hstate34 retainChecked35
  have hstate35 := replayWithCorners_sound hs hx hr hkept35 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hkept40 := retain_endpoints hstate39 retainChecked40
  have hstate40 := replayWithCorners_sound hs hx hr hkept40 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hkept44 := retain_endpoints hstate43 retainChecked44
  have hstate44 := replayWithCorners_sound hs hx hr hkept44 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hkept47 := retain_endpoints hstate46 retainChecked47
  have hstate47 := replayWithCorners_sound hs hx hr hkept47 checked47
  exact false_of_endpoints (index := areaIndex (0,5,6))
    (l := 0) (u := 5) (low := (57271/250000)) (high := (227571/1000000))
    hstate47 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6))) : False := by
  have hbox := BoundsRppmpm.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAEP
  exact Stage0.excluded p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hBEP hBFP

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.Rppmpmmpm
