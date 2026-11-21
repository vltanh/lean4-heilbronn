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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BCFSBoundsRppmmm

/-! The scalar contradiction of the BC/FS route BoundsRppmmmpmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.BoundsRppmmmpmm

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

def facts : List SFact := [Bracket.fact (7,9,4) false, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (5,6,2) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,5) true, Bracket.fact (6,2,1) false, Bracket.fact (6,0,3) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,4) false, Bracket.fact (2,6,8) false, Bracket.fact (4,6,9) false, Bracket.fact (2,1,7) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRppmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((342583278581/6902500000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((4606319700791/50200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,6,9) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((8181201766673/125500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (2,1,7) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((142564611/196093750000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (4,6,9) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  let tb12 := (Bracket.fact (5,6,2) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,8,5) true) :: (Bracket.fact (6,2,1) false) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,4) false) :: (Bracket.fact (2,6,8) false) :: tb4
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨4, .hull 5, .central true, .hull 4, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨7, .central false, .hull 2, .hull 3, false, false⟩, ⟨5, .hull 6, .central false, .hull 5, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩]) ht4 (by rfl)
  let tb15 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (7,8,2) false) :: (Bracket.fact (7,8,0) false) :: tb12
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨0, .central true, .hull 3, .hull 4, false, false⟩, ⟨1, .central true, .hull 2, .hull 3, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht12 (by rfl)
  exact ht15

def seeds : List Endpoint := [⟨149, false, (23253/50000)⟩, ⟨137, false, (1534490538149/2510000000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (26011782507/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨237, false, (29616111/50200000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨78, false, (33131449/50200000)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (411891945741/627500000000)⟩, ⟨37, false, (8433636157/12600200000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨125, true, (215608054259/627500000000)⟩, ⟨248, true, (279/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (26747/50000)⟩, ⟨245, true, (5275891581/31500500000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (549118407/3150050000)⟩, ⟨24, true, (549118407/3150050000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmmm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,9) false (23253/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((23253/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,7) false (1534490538149/2510000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 3 1 7 false
              [(1,[2, 9]), (1,[5, 8]), (-1,[2, 5])] ((1534490538149/2510000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (26011782507/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((26011782507/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,7) true (29616111/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 3 7 true
              [(1,[2, 9]), (-1,[1, 9])] ((29616111/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,7,8) false (33131449/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 7 8 false
              [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10])] ((33131449/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (411891945741/627500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((411891945741/627500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,7) true (8433636157/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 3 7 true
              [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8])] ((8433636157/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (215608054259/627500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-215608054259/627500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (26747/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-26747/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (5275891581/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-5275891581/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (549118407/3150050000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-549118407/3150050000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,4) true (549118407/3150050000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-549118407/3150050000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [[(1,[134]), (-1,[346]), (-1,[146]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (1,[36, 58]), (-1,[38, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,2,4,1⟩
def clause : Clause := [[(-1,[23, 134]), (1,[34, 123]), (-1,[13, 234])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,4,5,1,7⟩
def clause : Clause := [[(-1,[345, 137]), (-1,[134, 357]), (1,[347, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,4,1,6,7⟩
def clause : Clause := [[(-1,[134, 367]), (1,[346, 137]), (-1,[347, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,5,1,6,7⟩
def clause : Clause := [[(-1,[135, 367]), (1,[356, 137]), (-1,[357, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,0,3,6,7⟩
def clause : Clause := [[(-1,[35, 567]), (1,[56, 357]), (-1,[57, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,0,2,3,4⟩
def clause : Clause := [[(-1,[12, 134]), (1,[13, 124]), (-1,[14, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,2,3,4,7⟩
def clause : Clause := [[(-1,[123, 147]), (-1,[124, 137]), (1,[127, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(1,[134, 157]), (-1,[135, 147]), (-1,[137, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨7,0,3,4,1⟩
def clause : Clause := [[(-1,[37, 147]), (-1,[47, 137]), (1,[17, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 8 3 5 6 7
def clause : Clause := [[(1,[356, 78]), (-1,[567, 38]), (-1,[367, 58]), (-1,[357, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 4 3 1 6 7
def clause : Clause := [[(-1,[136, 247]), (1,[167, 234]), (-1,[367, 124]), (-1,[137, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 6 0 4 5 8
def clause : Clause := [[(-1,[45, 268]), (-1,[458, 26]), (-1,[58, 246]), (1,[48, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 5 0 2 4 6
def clause : Clause := [[(-1,[24, 356]), (-1,[246, 35]), (1,[46, 235]), (-1,[26, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 7 0 5 6 8
def clause : Clause := [[(-1,[56, 378]), (1,[568, 37]), (-1,[68, 357]), (-1,[58, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 4 1 3 5 6 7
def clause : Clause := [[(-1,[356, 147]), (-1,[567, 134]), (-1,[367, 145]), (1,[357, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 6 7 3 4 5 1
def clause : Clause := [[(-1,[345, 167]), (-1,[145, 367]), (1,[135, 467]), (-1,[134, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (3,5,1,6)
def clause : Clause := [[(1,[135]), (-1,[136]), (-1,[356]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(-1,[136]), (-1,[367]), (1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C35

namespace C36
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C36

namespace C37
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (2,4,8) 6
def clause : Clause := [[(1,[248]), (-1,[246]), (-1,[468]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.plucker ⟨5,0,6,7,8⟩
def clause : Clause := [[(1,[56, 578]), (-1,[57, 568]), (-1,[58, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.plucker ⟨1,0,3,4,7⟩
def clause : Clause := [[(-1,[13, 147]), (-1,[14, 137]), (1,[17, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (-1,[456, 123]), (1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 4 6 0 2 3 5
def clause : Clause := [[(-1,[23, 456]), (1,[235, 46]), (-1,[35, 246]), (-1,[25, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.six 4 7 0 2 3 5
def clause : Clause := [[(-1,[23, 457]), (-1,[235, 47]), (1,[35, 247]), (-1,[25, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.six 6 7 0 3 5 8
def clause : Clause := [[(1,[35, 678]), (-1,[358, 67]), (-1,[58, 367]), (-1,[38, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨5,2,1,6,9⟩
def clause : Clause := [[(-1,[125, 569]), (-1,[256, 159]), (1,[259, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (-1,[569, 123]), (1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.six 7 9 2 4 1 6
def clause : Clause := [[(-1,[124, 679]), (1,[146, 279]), (-1,[126, 479]), (-1,[246, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    signed_clause hs C35.terms (by simpa [C35.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C36.terms (by
      have h := p.upper_area.2
      norm_num [C36.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [17, 65, 37], ⟨56, false, (138099/200000)⟩⟩, ⟨.polynomial 1, [5, 41, 35], ⟨146, false, (138099/200000)⟩⟩, ⟨.polynomial 2, [6, 35, 28], ⟨347, false, (100899/200000)⟩⟩, ⟨.polynomial 3, [75, 62, 72, 69, 22], ⟨13, true, (106073/1000000)⟩⟩, ⟨.polynomial 4, [70, 57, 67, 62, 15], ⟨36, true, (103239/1000000)⟩⟩, ⟨.polynomial 5, [77, 46, 1, 57, 23], ⟨123, true, (28039/250000)⟩⟩, ⟨.polynomial 6, [78, 41, 72, 56, 14], ⟨38, true, (243/2500)⟩⟩, ⟨.polynomial 7, [49, 40, 48, 43, 9], ⟨347, true, (2259/20000)⟩⟩]
def state0 : List Endpoint := [⟨347, true, (2259/20000)⟩, ⟨38, true, (243/2500)⟩, ⟨123, true, (28039/250000)⟩, ⟨36, true, (103239/1000000)⟩, ⟨13, true, (106073/1000000)⟩, ⟨347, false, (100899/200000)⟩, ⟨146, false, (138099/200000)⟩, ⟨56, false, (138099/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [49, 40, 0, 42, 9], ⟨346, true, (61377/500000)⟩⟩, ⟨.polynomial 9, [47, 41, 45, 43, 10], ⟨356, true, (2993/25000)⟩⟩, ⟨.polynomial 10, [76, 32, 67, 0, 9], ⟨357, true, (27399/250000)⟩⟩, ⟨.polynomial 11, [80, 52, 72, 5, 16], ⟨13, true, (109337/1000000)⟩⟩, ⟨.polynomial 12, [6, 38, 60, 45, 16], ⟨127, true, (91089/500000)⟩⟩, ⟨.polynomial 13, [51, 39, 46, 43, 17], ⟨157, true, (2259/20000)⟩⟩, ⟨.polynomial 14, [78, 40, 74, 47, 11], ⟨17, true, (102863/1000000)⟩⟩, ⟨.polynomial 15, [8, 43, 71, 54, 28], ⟨358, true, (97719/1000000)⟩⟩]
def state1 : List Endpoint := [⟨358, true, (97719/1000000)⟩, ⟨17, true, (102863/1000000)⟩, ⟨157, true, (2259/20000)⟩, ⟨127, true, (91089/500000)⟩, ⟨13, true, (109337/1000000)⟩, ⟨357, true, (27399/250000)⟩, ⟨356, true, (2993/25000)⟩, ⟨346, true, (61377/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [38, 9, 48, 72, 5, 69, 26], ⟨356, true, (31733/250000)⟩⟩, ⟨.polynomial 17, [51, 63, 49, 65, 50, 64, 26], ⟨167, true, (63899/500000)⟩⟩, ⟨.polynomial 18, [80, 61, 46, 86, 74, 65, 31], ⟨256, true, (131659/1000000)⟩⟩, ⟨.polynomial 19, [90, 2, 66, 85, 87, 61, 27], ⟨46, true, (130353/1000000)⟩⟩, ⟨.polynomial 20, [78, 51, 73, 9, 76, 52, 36], ⟨568, true, (75211/500000)⟩⟩, ⟨.polynomial 21, [4, 47, 43, 62, 53, 51, 19], ⟨357, true, (63601/500000)⟩⟩, ⟨.polynomial 22, [64, 4, 52, 54, 63, 44, 24], ⟨467, true, (104749/1000000)⟩⟩, ⟨.polynomial 23, [18, 3, 14], ⟨34, true, (178173/500000)⟩⟩]
def state2 : List Endpoint := [⟨34, true, (178173/500000)⟩, ⟨467, true, (104749/1000000)⟩, ⟨357, true, (63601/500000)⟩, ⟨568, true, (75211/500000)⟩, ⟨46, true, (130353/1000000)⟩, ⟨256, true, (131659/1000000)⟩, ⟨167, true, (63899/500000)⟩, ⟨356, true, (31733/250000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [41, 81, 2], ⟨37, false, (656293/1000000)⟩⟩, ⟨.polynomial 25, [20, 79, 57], ⟨37, true, (289239/1000000)⟩⟩, ⟨.polynomial 26, [86, 11, 52], ⟨14, true, (288863/1000000)⟩⟩, ⟨.polynomial 27, [7, 80, 52], ⟨48, true, (316353/1000000)⟩⟩, ⟨.polynomial 28, [39, 81, 7], ⟨56, false, (633073/1000000)⟩⟩, ⟨.polynomial 29, [80, 76, 20], ⟨234, true, (154377/500000)⟩⟩, ⟨.polynomial 30, [81, 11, 13], ⟨235, true, (351591/1000000)⟩⟩, ⟨.polynomial 31, [33, 14, 65], ⟨156, false, (656563/1000000)⟩⟩]
def state3 : List Endpoint := [⟨156, false, (656563/1000000)⟩, ⟨235, true, (351591/1000000)⟩, ⟨234, true, (154377/500000)⟩, ⟨56, false, (633073/1000000)⟩, ⟨48, true, (316353/1000000)⟩, ⟨14, true, (288863/1000000)⟩, ⟨37, true, (289239/1000000)⟩, ⟨37, false, (656293/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [66, 64, 14], ⟨137, true, (156899/500000)⟩⟩, ⟨.polynomial 33, [59, 10, 15], ⟨146, true, (325547/1000000)⟩⟩, ⟨.polynomial 34, [20, 56, 16], ⟨156, true, (83437/250000)⟩⟩, ⟨.polynomial 35, [5], ⟨123, true, (154377/500000)⟩⟩, ⟨.polynomial 36, [74], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [54, 15, 94, 11, 30, 48], ⟨78, false, (645979/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [55, 16, 95, 12, 10, 77, 66], ⟨478, true, (62707/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [56, 17, 96, 13, 95, 23], ⟨578, true, (22217/200000)⟩⟩]
def state4 : List Endpoint := [⟨578, true, (22217/200000)⟩, ⟨478, true, (62707/500000)⟩, ⟨78, false, (645979/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨123, true, (154377/500000)⟩, ⟨156, true, (83437/250000)⟩, ⟨146, true, (325547/1000000)⟩, ⟨137, true, (156899/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [15, 72, 94, 35, 102, 82, 69], ⟨456, true, (123679/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [16, 73, 95, 36, 13, 80, 2], ⟨468, true, (129749/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [17, 74, 96, 37, 98, 26, 2], ⟨568, true, (184317/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [58, 72, 100, 103, 111, 90, 24], ⟨267, true, (98477/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,4, false⟩, [15, 66, 98, 101, 20, 86, 35], ⟨347, true, (157179/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [16, 67, 99, 102, 17, 73, 3], ⟨478, true, (131209/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [57, 3, 99, 104, 57], ⟨56, false, (299589/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [58, 4, 100, 105, 119, 16, 97], ⟨236, true, (120437/1000000)⟩⟩]
def state5 : List Endpoint := [⟨236, true, (120437/1000000)⟩, ⟨56, false, (299589/500000)⟩, ⟨478, true, (131209/1000000)⟩, ⟨347, true, (157179/1000000)⟩, ⟨267, true, (98477/1000000)⟩, ⟨568, true, (184317/1000000)⟩, ⟨468, true, (129749/1000000)⟩, ⟨456, true, (123679/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨236, true, (120437/1000000)⟩, ⟨56, false, (299589/500000)⟩, ⟨478, true, (131209/1000000)⟩, ⟨347, true, (157179/1000000)⟩, ⟨267, true, (98477/1000000)⟩, ⟨568, true, (184317/1000000)⟩, ⟨456, true, (123679/1000000)⟩, ⟨78, false, (645979/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨123, true, (154377/500000)⟩, ⟨156, true, (83437/250000)⟩, ⟨146, true, (325547/1000000)⟩, ⟨137, true, (156899/500000)⟩, ⟨156, false, (656563/1000000)⟩, ⟨14, true, (288863/1000000)⟩, ⟨37, true, (289239/1000000)⟩, ⟨467, true, (104749/1000000)⟩, ⟨357, true, (63601/500000)⟩, ⟨167, true, (63899/500000)⟩, ⟨356, true, (31733/250000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨127, true, (91089/500000)⟩, ⟨13, true, (109337/1000000)⟩, ⟨346, true, (61377/500000)⟩, ⟨38, true, (243/2500)⟩, ⟨149, false, (23253/50000)⟩, ⟨137, false, (1534490538149/2510000000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (26011782507/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨237, false, (29616111/50200000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨125, true, (215608054259/627500000000)⟩, ⟨248, true, (279/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (26747/50000)⟩, ⟨245, true, (5275891581/31500500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨27, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (549118407/3150050000)⟩, ⟨24, true, (549118407/3150050000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 7, 10, 11, 12, 13, 14, 15, 16, 21, 22, 25, 26, 30, 31, 32, 35, 36, 39, 41, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 59, 60, 61, 62, 65, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 80, 82, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 101, 103, 104, 105, 108, 110, 114, 115, 117, 118, 119, 120] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [34, 23, 60, 0, 72, 22, 14], ⟨16, true, (131043/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [35, 24, 61, 1, 72, 16, 69], ⟨67, true, (30163/250000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [33, 52, 6, 2, 60, 55, 4], ⟨468, true, (3253/25000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,3, true⟩, [33, 48, 24, 62, 37, 35], ⟨237, false, (294981/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [33, 15, 55, 27, 79, 78, 76], ⟨26, true, (25407/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [34, 16, 56, 28, 14, 66], ⟨126, true, (42859/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [35, 51, 18, 9, 81, 80, 78], ⟨27, true, (122113/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [36, 52, 19, 10, 59, 56], ⟨157, true, (117853/1000000)⟩⟩]
def state6 : List Endpoint := [⟨157, true, (117853/1000000)⟩, ⟨27, true, (122113/1000000)⟩, ⟨126, true, (42859/250000)⟩, ⟨26, true, (25407/250000)⟩, ⟨237, false, (294981/500000)⟩, ⟨468, true, (3253/25000)⟩, ⟨67, true, (30163/250000)⟩, ⟨16, true, (131043/1000000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [35, 18, 59, 27, 37, 57], ⟨146, false, (321729/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,9, true⟩, [36, 19, 60, 28, 37, 55, 34], ⟨469, false, (338019/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [36, 28, 60, 61, 64, 13], ⟨346, true, (129483/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [2, 29, 27, 56, 57, 54, 52], ⟨579, true, (59941/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [2, 52, 56, 28, 26, 11, 77], ⟨17, true, (125177/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [26, 31, 55, 5, 68, 67, 2], ⟨347, true, (205387/1000000)⟩⟩, ⟨.polynomial 37, [82, 1, 59], ⟨14, true, (311177/1000000)⟩⟩, ⟨.polynomial 38, [82, 13, 57], ⟨56, true, (76663/250000)⟩⟩]
def state7 : List Endpoint := [⟨56, true, (76663/250000)⟩, ⟨14, true, (311177/1000000)⟩, ⟨347, true, (205387/1000000)⟩, ⟨17, true, (125177/1000000)⟩, ⟨579, true, (59941/500000)⟩, ⟨346, true, (129483/1000000)⟩, ⟨469, false, (338019/500000)⟩, ⟨146, false, (321729/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 39, [76, 72, 13], ⟨248, true, (7903/25000)⟩⟩, ⟨.polynomial 2, [46, 3, 62], ⟨137, false, (144527/250000)⟩⟩, ⟨.polynomial 40, [60, 6, 58], ⟨569, true, (152941/500000)⟩⟩, ⟨.polynomial 4, [89, 83, 43, 3, 54], ⟨36, true, (107643/1000000)⟩⟩, ⟨.polynomial 6, [95, 40, 90, 83, 53], ⟨38, true, (97783/1000000)⟩⟩, ⟨.polynomial 8, [75, 71, 7, 72, 3], ⟨346, true, (36171/250000)⟩⟩, ⟨.polynomial 9, [74, 72, 39, 73, 4], ⟨356, true, (66053/500000)⟩⟩, ⟨.polynomial 10, [93, 65, 90, 0, 24], ⟨357, true, (64111/500000)⟩⟩]
def state8 : List Endpoint := [⟨357, true, (64111/500000)⟩, ⟨356, true, (66053/500000)⟩, ⟨346, true, (36171/250000)⟩, ⟨38, true, (97783/1000000)⟩, ⟨36, true, (107643/1000000)⟩, ⟨569, true, (152941/500000)⟩, ⟨137, false, (144527/250000)⟩, ⟨248, true, (7903/25000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨357, true, (64111/500000)⟩, ⟨346, true, (36171/250000)⟩, ⟨38, true, (97783/1000000)⟩, ⟨36, true, (107643/1000000)⟩, ⟨569, true, (152941/500000)⟩, ⟨137, false, (144527/250000)⟩, ⟨248, true, (7903/25000)⟩, ⟨56, true, (76663/250000)⟩, ⟨14, true, (311177/1000000)⟩, ⟨347, true, (205387/1000000)⟩, ⟨146, false, (321729/500000)⟩, ⟨157, true, (117853/1000000)⟩, ⟨27, true, (122113/1000000)⟩, ⟨126, true, (42859/250000)⟩, ⟨26, true, (25407/250000)⟩, ⟨237, false, (294981/500000)⟩, ⟨468, true, (3253/25000)⟩, ⟨67, true, (30163/250000)⟩, ⟨236, true, (120437/1000000)⟩, ⟨56, false, (299589/500000)⟩, ⟨568, true, (184317/1000000)⟩, ⟨456, true, (123679/1000000)⟩, ⟨78, false, (645979/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨123, true, (154377/500000)⟩, ⟨137, true, (156899/500000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨125, true, (215608054259/627500000000)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (26747/50000)⟩, ⟨245, true, (5275891581/31500500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (549118407/3150050000)⟩, ⟨24, true, (549118407/3150050000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 29, 30, 31, 32, 33, 36, 51, 53, 54, 57, 58, 59, 60, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 41, [60, 20, 59, 37, 19], ⟨578, true, (5453/40000)⟩⟩, ⟨.polynomial 11, [65, 50, 9, 25, 29], ⟨13, true, (183251/1000000)⟩⟩, ⟨.polynomial 42, [0, 42, 10, 27, 29], ⟨17, true, (130849/1000000)⟩⟩, ⟨.polynomial 15, [5, 45, 62, 51, 36], ⟨358, true, (97791/1000000)⟩⟩, ⟨.polynomial 16, [41, 6, 49, 63, 4, 61, 26], ⟨356, true, (2649/20000)⟩⟩, ⟨.polynomial 17, [51, 57, 50, 59, 30, 58, 35], ⟨167, true, (132701/1000000)⟩⟩, ⟨.polynomial 43, [61, 52, 27, 30, 59, 53, 33], ⟨256, true, (67487/500000)⟩⟩, ⟨.polynomial 21, [2, 47, 44, 56, 52, 51, 17], ⟨357, true, (68649/500000)⟩⟩]
def state9 : List Endpoint := [⟨357, true, (68649/500000)⟩, ⟨256, true, (67487/500000)⟩, ⟨167, true, (132701/1000000)⟩, ⟨356, true, (2649/20000)⟩, ⟨358, true, (97791/1000000)⟩, ⟨17, true, (130849/1000000)⟩, ⟨13, true, (183251/1000000)⟩, ⟨578, true, (5453/40000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 44, [75, 29, 71, 61, 73, 9, 37], ⟨46, true, (33621/250000)⟩⟩, ⟨.polynomial 22, [59, 3, 53, 54, 58, 46, 35], ⟨467, true, (105439/1000000)⟩⟩, ⟨.polynomial 24, [45, 70, 2], ⟨37, false, (646197/1000000)⟩⟩, ⟨.polynomial 25, [14, 28, 56], ⟨37, true, (64259/200000)⟩⟩, ⟨.polynomial 26, [73, 9, 52], ⟨14, true, (316849/1000000)⟩⟩, ⟨.polynomial 27, [4, 70, 29], ⟨48, true, (89401/250000)⟩⟩, ⟨.polynomial 29, [32, 67, 15], ⟨234, true, (358121/1000000)⟩⟩, ⟨.polynomial 31, [41, 10, 61], ⟨156, false, (130209/200000)⟩⟩]
def state10 : List Endpoint := [⟨156, false, (130209/200000)⟩, ⟨234, true, (358121/1000000)⟩, ⟨48, true, (89401/250000)⟩, ⟨14, true, (316849/1000000)⟩, ⟨37, true, (64259/200000)⟩, ⟨37, false, (646197/1000000)⟩, ⟨467, true, (105439/1000000)⟩, ⟨46, true, (33621/250000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 32, [62, 61, 10], ⟨137, true, (318701/1000000)⟩⟩, ⟨.polynomial 33, [57, 7, 11], ⟨146, true, (16557/50000)⟩⟩, ⟨.polynomial 34, [29, 55, 12], ⟨156, true, (171777/500000)⟩⟩, ⟨.polynomial 35, [4], ⟨123, true, (358121/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [55, 12, 80, 8, 22, 51], ⟨78, false, (635821/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [56, 13, 81, 9, 7, 69, 63], ⟨478, true, (8403/62500)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [11, 67, 39, 25, 84, 72, 65], ⟨456, true, (15683/125000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [12, 68, 40, 26, 9, 71, 1], ⟨468, true, (27597/200000)⟩⟩]
def state11 : List Endpoint := [⟨468, true, (27597/200000)⟩, ⟨456, true, (15683/125000)⟩, ⟨478, true, (8403/62500)⟩, ⟨78, false, (635821/1000000)⟩, ⟨123, true, (358121/1000000)⟩, ⟨156, true, (171777/500000)⟩, ⟨146, true, (16557/50000)⟩, ⟨137, true, (318701/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [13, 69, 41, 27, 83, 20, 23], ⟨568, true, (38003/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [59, 65, 22, 86, 39, 78, 38], ⟨267, true, (103753/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [59, 2, 83, 17, 93, 11, 82], ⟨236, true, (7859/62500)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [46, 64, 44, 87, 13, 69, 3], ⟨478, true, (35263/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [59, 3, 85, 35, 59], ⟨56, false, (14837/25000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [59, 30, 82, 2, 41, 17, 90], ⟨67, true, (131551/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [45, 75, 4, 3, 36, 78, 2], ⟨468, true, (138413/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [58, 13, 77, 32, 11, 85], ⟨126, true, (192057/1000000)⟩⟩]
def state12 : List Endpoint := [⟨126, true, (192057/1000000)⟩, ⟨468, true, (138413/1000000)⟩, ⟨67, true, (131551/1000000)⟩, ⟨56, false, (14837/25000)⟩, ⟨478, true, (35263/250000)⟩, ⟨236, true, (7859/62500)⟩, ⟨267, true, (103753/1000000)⟩, ⟨568, true, (38003/200000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [59, 72, 15, 41, 99, 98, 96], ⟨27, true, (15321/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [60, 73, 16, 42, 31, 20], ⟨17, true, (33663/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [61, 74, 17, 43, 81, 78], ⟨157, true, (7409/62500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [61, 16, 81, 30, 62, 79], ⟨146, false, (31897/50000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [41, 30, 81, 82, 83, 28], ⟨356, true, (13373/100000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [1, 31, 27, 77, 78, 75, 41], ⟨579, true, (62017/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [22, 32, 75, 3, 88, 87, 39], ⟨347, true, (41771/200000)⟩⟩, ⟨.polynomial 37, [100, 5, 79], ⟨14, true, (80163/250000)⟩⟩]
def state13 : List Endpoint := [⟨14, true, (80163/250000)⟩, ⟨347, true, (41771/200000)⟩, ⟨579, true, (62017/500000)⟩, ⟨356, true, (13373/100000)⟩, ⟨146, false, (31897/50000)⟩, ⟨157, true, (7409/62500)⟩, ⟨17, true, (33663/250000)⟩, ⟨27, true, (15321/125000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨14, true, (80163/250000)⟩, ⟨347, true, (41771/200000)⟩, ⟨579, true, (62017/500000)⟩, ⟨356, true, (13373/100000)⟩, ⟨146, false, (31897/50000)⟩, ⟨157, true, (7409/62500)⟩, ⟨27, true, (15321/125000)⟩, ⟨126, true, (192057/1000000)⟩, ⟨468, true, (138413/1000000)⟩, ⟨67, true, (131551/1000000)⟩, ⟨56, false, (14837/25000)⟩, ⟨478, true, (35263/250000)⟩, ⟨236, true, (7859/62500)⟩, ⟨267, true, (103753/1000000)⟩, ⟨568, true, (38003/200000)⟩, ⟨456, true, (15683/125000)⟩, ⟨78, false, (635821/1000000)⟩, ⟨123, true, (358121/1000000)⟩, ⟨137, true, (318701/1000000)⟩, ⟨357, true, (68649/500000)⟩, ⟨256, true, (67487/500000)⟩, ⟨358, true, (97791/1000000)⟩, ⟨38, true, (97783/1000000)⟩, ⟨26, true, (25407/250000)⟩, ⟨345, false, (153/500)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨125, true, (215608054259/627500000000)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (26747/50000)⟩, ⟨245, true, (5275891581/31500500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (549118407/3150050000)⟩, ⟨24, true, (549118407/3150050000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 20, 23, 32, 33, 36, 42, 54, 63, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 38, [59, 9, 36], ⟨56, true, (317551/1000000)⟩⟩, ⟨.polynomial 45, [13, 21, 4], ⟨235, true, (24653/62500)⟩⟩, ⟨.polynomial 46, [14, 15, 46], ⟨237, true, (322497/1000000)⟩⟩, ⟨.polynomial 2, [29, 4, 42], ⟨137, false, (7183/12500)⟩⟩, ⟨.polynomial 40, [40, 6, 39], ⟨569, true, (155017/500000)⟩⟩, ⟨.polynomial 4, [67, 61, 27, 4, 35], ⟨36, true, (109063/1000000)⟩⟩, ⟨.polynomial 6, [72, 27, 68, 61, 34], ⟨38, true, (1528/15625)⟩⟩, ⟨.polynomial 8, [55, 51, 8, 52, 3], ⟨346, true, (73059/500000)⟩⟩]
def state14 : List Endpoint := [⟨346, true, (73059/500000)⟩, ⟨38, true, (1528/15625)⟩, ⟨36, true, (109063/1000000)⟩, ⟨569, true, (155017/500000)⟩, ⟨137, false, (7183/12500)⟩, ⟨237, true, (322497/1000000)⟩, ⟨235, true, (24653/62500)⟩, ⟨56, true, (317551/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 41, [67, 22, 66, 44, 18], ⟨578, true, (138527/1000000)⟩⟩, ⟨.polynomial 11, [72, 57, 9, 26, 36], ⟨13, true, (204649/1000000)⟩⟩, ⟨.polynomial 42, [0, 49, 10, 28, 36], ⟨17, true, (69153/500000)⟩⟩, ⟨.polynomial 15, [4, 52, 69, 58, 43], ⟨358, true, (1528/15625)⟩⟩, ⟨.polynomial 16, [48, 5, 56, 70, 31, 68, 28], ⟨356, true, (27179/200000)⟩⟩, ⟨.polynomial 17, [58, 64, 57, 66, 31, 65, 42], ⟨167, true, (8337/62500)⟩⟩, ⟨.polynomial 43, [68, 59, 29, 31, 66, 60, 40], ⟨256, true, (14267/100000)⟩⟩, ⟨.polynomial 21, [2, 54, 51, 63, 59, 58, 19], ⟨357, true, (34747/250000)⟩⟩]
def state15 : List Endpoint := [⟨357, true, (34747/250000)⟩, ⟨256, true, (14267/100000)⟩, ⟨167, true, (8337/62500)⟩, ⟨356, true, (27179/200000)⟩, ⟨358, true, (1528/15625)⟩, ⟨17, true, (69153/500000)⟩, ⟨13, true, (204649/1000000)⟩, ⟨578, true, (138527/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 44, [82, 31, 78, 68, 80, 8, 44], ⟨46, true, (135037/1000000)⟩⟩, ⟨.polynomial 47, [83, 59, 15, 77, 81, 18, 51], ⟨247, true, (46629/500000)⟩⟩, ⟨.polynomial 48, [6, 27, 76, 62, 11, 54, 52], ⟨678, true, (9869/100000)⟩⟩, ⟨.polynomial 22, [68, 5, 62, 63, 67, 55, 44], ⟨467, true, (105537/1000000)⟩⟩, ⟨.polynomial 24, [54, 79, 4], ⟨37, false, (644507/1000000)⟩⟩, ⟨.polynomial 25, [15, 30, 65], ⟨37, true, (166807/500000)⟩⟩, ⟨.polynomial 26, [82, 11, 61], ⟨14, true, (162153/500000)⟩⟩, ⟨.polynomial 27, [6, 79, 31], ⟨48, true, (7329/20000)⟩⟩]
def state16 : List Endpoint := [⟨48, true, (7329/20000)⟩, ⟨14, true, (162153/500000)⟩, ⟨37, true, (166807/500000)⟩, ⟨37, false, (644507/1000000)⟩, ⟨467, true, (105537/1000000)⟩, ⟨678, true, (9869/100000)⟩, ⟨247, true, (46629/500000)⟩, ⟨46, true, (135037/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 29, [36, 76, 16], ⟨234, true, (182431/500000)⟩⟩, ⟨.polynomial 31, [50, 12, 70], ⟨156, false, (1619/2500)⟩⟩, ⟨.polynomial 32, [71, 70, 12], ⟨137, true, (9981/31250)⟩⟩, ⟨.polynomial 33, [66, 7, 13], ⟨146, true, (331929/1000000)⟩⟩, ⟨.polynomial 34, [33, 64, 14], ⟨156, true, (43117/125000)⟩⟩, ⟨.polynomial 35, [4], ⟨123, true, (182431/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [64, 14, 89, 8, 23, 60], ⟨78, false, (63413/100000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [10, 75, 40, 25, 92, 80, 73], ⟨456, true, (25213/200000)⟩⟩]
def state17 : List Endpoint := [⟨456, true, (25213/200000)⟩, ⟨78, false, (63413/100000)⟩, ⟨123, true, (182431/500000)⟩, ⟨156, true, (43117/125000)⟩, ⟨146, true, (331929/1000000)⟩, ⟨137, true, (9981/31250)⟩, ⟨156, false, (1619/2500)⟩, ⟨234, true, (182431/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [11, 76, 41, 26, 8, 79, 43], ⟨468, true, (140589/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [12, 77, 42, 27, 91, 21, 24], ⟨568, true, (38143/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [67, 73, 23, 94, 57, 86, 41], ⟨267, true, (106299/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [45, 71, 44, 94, 11, 76, 2], ⟨478, true, (143307/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [66, 2, 92, 35, 66], ⟨56, false, (29639/50000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [6, 18, 93, 46, 103, 34, 92], ⟨236, true, (126657/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [67, 30, 90, 0, 44, 16, 98], ⟨67, true, (133451/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [65, 11, 84, 31, 9, 92], ⟨126, true, (194933/1000000)⟩⟩]
def state18 : List Endpoint := [⟨126, true, (194933/1000000)⟩, ⟨67, true, (133451/1000000)⟩, ⟨236, true, (126657/1000000)⟩, ⟨56, false, (29639/50000)⟩, ⟨478, true, (143307/1000000)⟩, ⟨267, true, (106299/1000000)⟩, ⟨568, true, (38143/200000)⟩, ⟨468, true, (140589/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨126, true, (194933/1000000)⟩, ⟨67, true, (133451/1000000)⟩, ⟨236, true, (126657/1000000)⟩, ⟨56, false, (29639/50000)⟩, ⟨478, true, (143307/1000000)⟩, ⟨267, true, (106299/1000000)⟩, ⟨568, true, (38143/200000)⟩, ⟨468, true, (140589/1000000)⟩, ⟨456, true, (25213/200000)⟩, ⟨78, false, (63413/100000)⟩, ⟨123, true, (182431/500000)⟩, ⟨156, true, (43117/125000)⟩, ⟨137, true, (9981/31250)⟩, ⟨156, false, (1619/2500)⟩, ⟨14, true, (162153/500000)⟩, ⟨467, true, (105537/1000000)⟩, ⟨247, true, (46629/500000)⟩, ⟨357, true, (34747/250000)⟩, ⟨256, true, (14267/100000)⟩, ⟨167, true, (8337/62500)⟩, ⟨356, true, (27179/200000)⟩, ⟨358, true, (1528/15625)⟩, ⟨13, true, (204649/1000000)⟩, ⟨346, true, (73059/500000)⟩, ⟨38, true, (1528/15625)⟩, ⟨569, true, (155017/500000)⟩, ⟨347, true, (41771/200000)⟩, ⟨26, true, (25407/250000)⟩, ⟨345, false, (153/500)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨125, true, (215608054259/627500000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (26747/50000)⟩, ⟨245, true, (5275891581/31500500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (549118407/3150050000)⟩, ⟨24, true, (549118407/3150050000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 17, 20, 22, 24, 25, 26, 27, 28, 30, 32, 33, 35, 41, 63, 64, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [30, 42, 12, 26, 68, 67, 65], ⟨27, true, (15329/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [31, 43, 13, 27, 23, 15], ⟨17, true, (13989/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [32, 44, 14, 28, 51, 48], ⟨157, true, (118641/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [32, 14, 51, 23, 33, 49], ⟨146, false, (126899/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [0, 23, 19, 46, 47, 44, 29], ⟨579, true, (124811/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [18, 24, 44, 2, 57, 56, 28], ⟨347, true, (8383/40000)⟩⟩, ⟨.polynomial 37, [68, 4, 48], ⟨14, true, (32589/100000)⟩⟩, ⟨.polynomial 38, [68, 8, 46], ⟨56, true, (319451/1000000)⟩⟩]
def state19 : List Endpoint := [⟨56, true, (319451/1000000)⟩, ⟨14, true, (32589/100000)⟩, ⟨347, true, (8383/40000)⟩, ⟨579, true, (124811/1000000)⟩, ⟨146, false, (126899/200000)⟩, ⟨157, true, (118641/1000000)⟩, ⟨17, true, (13989/100000)⟩, ⟨27, true, (15329/125000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 45, [10, 26, 28], ⟨235, true, (202611/500000)⟩⟩, ⟨.polynomial 46, [11, 14, 56], ⟨237, true, (81489/250000)⟩⟩, ⟨.polynomial 2, [40, 4, 52], ⟨137, false, (3587/6250)⟩⟩, ⟨.polynomial 40, [50, 6, 49], ⟨569, true, (310811/1000000)⟩⟩, ⟨.polynomial 4, [76, 70, 36, 4, 46], ⟨36, true, (54639/500000)⟩⟩, ⟨.polynomial 8, [64, 60, 7, 61, 2], ⟨346, true, (73209/500000)⟩⟩, ⟨.polynomial 41, [75, 20, 74, 53, 17], ⟨578, true, (138801/1000000)⟩⟩, ⟨.polynomial 11, [80, 66, 8, 25, 46], ⟨13, true, (13081/62500)⟩⟩]
def state20 : List Endpoint := [⟨13, true, (13081/62500)⟩, ⟨578, true, (138801/1000000)⟩, ⟨346, true, (73209/500000)⟩, ⟨36, true, (54639/500000)⟩, ⟨569, true, (310811/1000000)⟩, ⟨137, false, (3587/6250)⟩, ⟨237, true, (81489/250000)⟩, ⟨235, true, (202611/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 42, [0, 58, 9, 28, 46], ⟨17, true, (881/6250)⟩⟩, ⟨.polynomial 16, [56, 41, 64, 77, 34, 75, 26], ⟨356, true, (27301/200000)⟩⟩, ⟨.polynomial 17, [66, 34, 65, 73, 30, 72, 51], ⟨167, true, (66763/500000)⟩⟩, ⟨.polynomial 43, [75, 67, 27, 29, 73, 68, 49], ⟨256, true, (28777/200000)⟩⟩, ⟨.polynomial 21, [2, 62, 59, 71, 67, 66, 16], ⟨357, true, (17479/125000)⟩⟩, ⟨.polynomial 44, [89, 29, 85, 75, 87, 7, 53], ⟨46, true, (135181/1000000)⟩⟩, ⟨.polynomial 47, [90, 67, 13, 84, 88, 16, 59], ⟨247, true, (5909/62500)⟩⟩, ⟨.polynomial 48, [44, 24, 83, 70, 47, 62, 60], ⟨678, true, (49451/500000)⟩⟩]
def state21 : List Endpoint := [⟨678, true, (49451/500000)⟩, ⟨247, true, (5909/62500)⟩, ⟨46, true, (135181/1000000)⟩, ⟨357, true, (17479/125000)⟩, ⟨256, true, (28777/200000)⟩, ⟨167, true, (66763/500000)⟩, ⟨356, true, (27301/200000)⟩, ⟨17, true, (881/6250)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 22, [76, 5, 70, 71, 75, 63, 53], ⟨467, true, (26389/250000)⟩⟩, ⟨.polynomial 24, [62, 86, 4], ⟨37, false, (643663/1000000)⟩⟩, ⟨.polynomial 25, [13, 27, 73], ⟨37, true, (335729/1000000)⟩⟩, ⟨.polynomial 26, [89, 10, 69], ⟨14, true, (4087/12500)⟩⟩, ⟨.polynomial 27, [6, 86, 35], ⟨48, true, (36877/100000)⟩⟩, ⟨.polynomial 29, [31, 83, 15], ⟨234, true, (14643/40000)⟩⟩, ⟨.polynomial 31, [59, 12, 78], ⟨156, false, (64699/100000)⟩⟩, ⟨.polynomial 32, [79, 78, 12], ⟨137, true, (159763/500000)⟩⟩]
def state22 : List Endpoint := [⟨137, true, (159763/500000)⟩, ⟨156, false, (64699/100000)⟩, ⟨234, true, (14643/40000)⟩, ⟨48, true, (36877/100000)⟩, ⟨14, true, (4087/12500)⟩, ⟨37, true, (335729/1000000)⟩, ⟨37, false, (643663/1000000)⟩, ⟨467, true, (26389/250000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 33, [74, 7, 13], ⟨146, true, (166041/500000)⟩⟩, ⟨.polynomial 34, [30, 72, 14], ⟨156, true, (345167/1000000)⟩⟩, ⟨.polynomial 35, [4], ⟨123, true, (14643/40000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [72, 14, 96, 8, 59, 69], ⟨78, false, (316643/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [10, 83, 37, 23, 99, 88, 81], ⟨456, true, (126199/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [11, 84, 38, 24, 8, 87, 41], ⟨468, true, (28277/200000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [12, 85, 39, 25, 98, 59, 23], ⟨568, true, (190897/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [75, 81, 22, 101, 66, 93, 39], ⟨267, true, (21331/200000)⟩⟩]
def state23 : List Endpoint := [⟨267, true, (21331/200000)⟩, ⟨568, true, (190897/1000000)⟩, ⟨468, true, (28277/200000)⟩, ⟨456, true, (126199/1000000)⟩, ⟨78, false, (316643/500000)⟩, ⟨123, true, (14643/40000)⟩, ⟨156, true, (345167/1000000)⟩, ⟨146, true, (166041/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨267, true, (21331/200000)⟩, ⟨568, true, (190897/1000000)⟩, ⟨468, true, (28277/200000)⟩, ⟨456, true, (126199/1000000)⟩, ⟨78, false, (316643/500000)⟩, ⟨123, true, (14643/40000)⟩, ⟨156, true, (345167/1000000)⟩, ⟨146, true, (166041/500000)⟩, ⟨137, true, (159763/500000)⟩, ⟨156, false, (64699/100000)⟩, ⟨48, true, (36877/100000)⟩, ⟨14, true, (4087/12500)⟩, ⟨37, true, (335729/1000000)⟩, ⟨467, true, (26389/250000)⟩, ⟨678, true, (49451/500000)⟩, ⟨247, true, (5909/62500)⟩, ⟨357, true, (17479/125000)⟩, ⟨256, true, (28777/200000)⟩, ⟨167, true, (66763/500000)⟩, ⟨356, true, (27301/200000)⟩, ⟨13, true, (13081/62500)⟩, ⟨346, true, (73209/500000)⟩, ⟨569, true, (310811/1000000)⟩, ⟨237, true, (81489/250000)⟩, ⟨56, true, (319451/1000000)⟩, ⟨347, true, (8383/40000)⟩, ⟨27, true, (15329/125000)⟩, ⟨67, true, (133451/1000000)⟩, ⟨56, false, (29639/50000)⟩, ⟨358, true, (1528/15625)⟩, ⟨38, true, (1528/15625)⟩, ⟨26, true, (25407/250000)⟩, ⟨345, false, (153/500)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨125, true, (215608054259/627500000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (26747/50000)⟩, ⟨245, true, (5275891581/31500500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (549118407/3150050000)⟩, ⟨24, true, (549118407/3150050000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 15, 16, 17, 19, 20, 21, 22, 24, 26, 28, 30, 32, 34, 39, 41, 43, 61, 64, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [28, 43, 27, 65, 10, 48, 2], ⟨478, true, (28771/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [39, 2, 63, 25, 39], ⟨56, false, (296299/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [6, 16, 64, 29, 74, 25, 63], ⟨236, true, (12721/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [40, 24, 61, 0, 29, 15, 69], ⟨67, true, (133777/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [38, 11, 56, 25, 9, 63], ⟨126, true, (3054/15625)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [39, 51, 13, 30, 77, 76, 74], ⟨27, true, (24529/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [40, 52, 14, 31, 26, 17], ⟨17, true, (707/5000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [41, 53, 15, 32, 60, 57], ⟨157, true, (5933/50000)⟩⟩]
def state24 : List Endpoint := [⟨157, true, (5933/50000)⟩, ⟨17, true, (707/5000)⟩, ⟨27, true, (24529/200000)⟩, ⟨126, true, (3054/15625)⟩, ⟨67, true, (133777/1000000)⟩, ⟨236, true, (12721/100000)⟩, ⟨56, false, (296299/500000)⟩, ⟨478, true, (28771/200000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [41, 14, 60, 27, 42, 58], ⟨146, false, (126777/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [0, 27, 22, 55, 56, 53, 31], ⟨579, true, (24991/200000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [19, 28, 53, 2, 66, 65, 31], ⟨347, true, (13107/62500)⟩⟩, ⟨.polynomial 37, [77, 4, 57], ⟨14, true, (1637/5000)⟩⟩, ⟨.polynomial 38, [77, 8, 55], ⟨56, true, (319777/1000000)⟩⟩, ⟨.polynomial 45, [10, 30, 32], ⟨235, true, (1019/2500)⟩⟩, ⟨.polynomial 46, [11, 14, 65], ⟨237, true, (65373/200000)⟩⟩, ⟨.polynomial 2, [49, 4, 61], ⟨137, false, (573783/1000000)⟩⟩]
def state25 : List Endpoint := [⟨137, false, (573783/1000000)⟩, ⟨237, true, (65373/200000)⟩, ⟨235, true, (1019/2500)⟩, ⟨56, true, (319777/1000000)⟩, ⟨14, true, (1637/5000)⟩, ⟨347, true, (13107/62500)⟩, ⟨579, true, (24991/200000)⟩, ⟨146, false, (126777/200000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 40, [59, 6, 58], ⟨569, true, (62191/200000)⟩⟩, ⟨.polynomial 4, [85, 79, 47, 4, 55], ⟨36, true, (54657/500000)⟩⟩, ⟨.polynomial 8, [73, 69, 7, 70, 2], ⟨346, true, (5859/40000)⟩⟩, ⟨.polynomial 41, [84, 20, 83, 62, 17], ⟨578, true, (17359/125000)⟩⟩, ⟨.polynomial 11, [89, 75, 8, 25, 55], ⟨13, true, (210377/1000000)⟩⟩, ⟨.polynomial 42, [0, 67, 9, 29, 55], ⟨17, true, (5667/40000)⟩⟩, ⟨.polynomial 16, [65, 52, 73, 86, 38, 84, 26], ⟨356, true, (136811/1000000)⟩⟩, ⟨.polynomial 17, [75, 38, 74, 82, 31, 81, 60], ⟨167, true, (66863/500000)⟩⟩]
def state26 : List Endpoint := [⟨167, true, (66863/500000)⟩, ⟨356, true, (136811/1000000)⟩, ⟨17, true, (5667/40000)⟩, ⟨13, true, (210377/1000000)⟩, ⟨578, true, (17359/125000)⟩, ⟨346, true, (5859/40000)⟩, ⟨36, true, (54657/500000)⟩, ⟨569, true, (62191/200000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 43, [84, 76, 27, 29, 82, 77, 58], ⟨256, true, (28823/200000)⟩⟩, ⟨.polynomial 21, [2, 71, 68, 80, 76, 75, 16], ⟨357, true, (140011/1000000)⟩⟩, ⟨.polynomial 44, [98, 29, 94, 84, 96, 7, 62], ⟨46, true, (13521/100000)⟩⟩, ⟨.polynomial 47, [99, 76, 13, 93, 97, 16, 68], ⟨247, true, (11853/125000)⟩⟩, ⟨.polynomial 48, [57, 24, 92, 79, 58, 71, 69], ⟨678, true, (49469/500000)⟩⟩, ⟨.polynomial 22, [85, 5, 79, 80, 84, 72, 62], ⟨467, true, (6599/62500)⟩⟩, ⟨.polynomial 24, [71, 95, 4], ⟨37, false, (160871/250000)⟩⟩, ⟨.polynomial 25, [13, 27, 82], ⟨37, true, (336091/1000000)⟩⟩]
def state27 : List Endpoint := [⟨37, true, (336091/1000000)⟩, ⟨37, false, (160871/250000)⟩, ⟨467, true, (6599/62500)⟩, ⟨678, true, (49469/500000)⟩, ⟨247, true, (11853/125000)⟩, ⟨46, true, (13521/100000)⟩, ⟨357, true, (140011/1000000)⟩, ⟨256, true, (28823/200000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨37, true, (336091/1000000)⟩, ⟨37, false, (160871/250000)⟩, ⟨467, true, (6599/62500)⟩, ⟨678, true, (49469/500000)⟩, ⟨247, true, (11853/125000)⟩, ⟨46, true, (13521/100000)⟩, ⟨357, true, (140011/1000000)⟩, ⟨256, true, (28823/200000)⟩, ⟨167, true, (66863/500000)⟩, ⟨356, true, (136811/1000000)⟩, ⟨17, true, (5667/40000)⟩, ⟨13, true, (210377/1000000)⟩, ⟨578, true, (17359/125000)⟩, ⟨346, true, (5859/40000)⟩, ⟨36, true, (54657/500000)⟩, ⟨569, true, (62191/200000)⟩, ⟨237, true, (65373/200000)⟩, ⟨56, true, (319777/1000000)⟩, ⟨347, true, (13107/62500)⟩, ⟨157, true, (5933/50000)⟩, ⟨27, true, (24529/200000)⟩, ⟨126, true, (3054/15625)⟩, ⟨67, true, (133777/1000000)⟩, ⟨236, true, (12721/100000)⟩, ⟨56, false, (296299/500000)⟩, ⟨478, true, (28771/200000)⟩, ⟨468, true, (28277/200000)⟩, ⟨358, true, (1528/15625)⟩, ⟨38, true, (1528/15625)⟩, ⟨26, true, (25407/250000)⟩, ⟨345, false, (153/500)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨125, true, (215608054259/627500000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (26747/50000)⟩, ⟨245, true, (5275891581/31500500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (549118407/3150050000)⟩, ⟨24, true, (549118407/3150050000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 21, 24, 26, 27, 28, 29, 30, 31, 34, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 26, [64, 10, 44], ⟨14, true, (13107/40000)⟩⟩, ⟨.polynomial 27, [6, 61, 27], ⟨48, true, (73919/200000)⟩⟩, ⟨.polynomial 29, [25, 58, 15], ⟨234, true, (73337/200000)⟩⟩, ⟨.polynomial 31, [34, 12, 53], ⟨156, false, (161671/250000)⟩⟩, ⟨.polynomial 32, [54, 53, 12], ⟨137, true, (159863/500000)⟩⟩, ⟨.polynomial 33, [49, 7, 13], ⟨146, true, (33231/100000)⟩⟩, ⟨.polynomial 34, [25, 47, 14], ⟨156, true, (172693/500000)⟩⟩, ⟨.polynomial 35, [4], ⟨123, true, (73337/200000)⟩⟩]
def state28 : List Endpoint := [⟨123, true, (73337/200000)⟩, ⟨156, true, (172693/500000)⟩, ⟨146, true, (33231/100000)⟩, ⟨137, true, (159863/500000)⟩, ⟨156, false, (161671/250000)⟩, ⟨234, true, (73337/200000)⟩, ⟨48, true, (73919/200000)⟩, ⟨14, true, (13107/40000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [47, 14, 71, 8, 36, 44], ⟨78, false, (633107/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [10, 58, 31, 23, 74, 63, 56], ⟨456, true, (126223/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [11, 59, 32, 24, 8, 62, 35], ⟨468, true, (70807/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [12, 60, 33, 25, 73, 38, 23], ⟨568, true, (95469/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [50, 56, 22, 76, 41, 68, 33], ⟨267, true, (106719/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [37, 54, 35, 76, 11, 59, 2], ⟨478, true, (144037/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [50, 2, 74, 31, 50], ⟨56, false, (592557/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [6, 18, 75, 37, 85, 31, 74], ⟨236, true, (127353/1000000)⟩⟩]
def state29 : List Endpoint := [⟨236, true, (127353/1000000)⟩, ⟨56, false, (592557/1000000)⟩, ⟨478, true, (144037/1000000)⟩, ⟨267, true, (106719/1000000)⟩, ⟨568, true, (95469/500000)⟩, ⟨468, true, (70807/500000)⟩, ⟨456, true, (126223/1000000)⟩, ⟨78, false, (633107/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [51, 29, 72, 0, 36, 16, 80], ⟨67, true, (133833/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [49, 11, 67, 30, 9, 74], ⟨126, true, (97891/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [50, 62, 13, 36, 88, 87, 85], ⟨27, true, (122663/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [51, 63, 14, 37, 30, 18], ⟨17, true, (2837/20000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [52, 64, 15, 38, 71, 68], ⟨157, true, (3709/31250)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [52, 14, 71, 30, 53, 69], ⟨146, false, (633579/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [0, 30, 24, 66, 67, 64, 37], ⟨579, true, (1953/15625)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [19, 31, 64, 2, 77, 76, 36], ⟨347, true, (52441/250000)⟩⟩]
def state30 : List Endpoint := [⟨347, true, (52441/250000)⟩, ⟨579, true, (1953/15625)⟩, ⟨146, false, (633579/1000000)⟩, ⟨157, true, (3709/31250)⟩, ⟨17, true, (2837/20000)⟩, ⟨27, true, (122663/1000000)⟩, ⟨126, true, (97891/500000)⟩, ⟨67, true, (133833/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 37, [88, 4, 68], ⟨14, true, (6557/20000)⟩⟩, ⟨.polynomial 38, [88, 8, 66], ⟨56, true, (319833/1000000)⟩⟩, ⟨.polynomial 45, [10, 33, 35], ⟨235, true, (408279/1000000)⟩⟩, ⟨.polynomial 46, [11, 14, 76], ⟨237, true, (10221/31250)⟩⟩, ⟨.polynomial 2, [60, 4, 72], ⟨137, false, (573731/1000000)⟩⟩, ⟨.polynomial 40, [70, 6, 69], ⟨569, true, (19437/62500)⟩⟩, ⟨.polynomial 4, [96, 90, 58, 4, 66], ⟨36, true, (2733/25000)⟩⟩, ⟨.polynomial 8, [84, 80, 7, 81, 2], ⟨346, true, (146497/1000000)⟩⟩]
def state31 : List Endpoint := [⟨346, true, (146497/1000000)⟩, ⟨36, true, (2733/25000)⟩, ⟨569, true, (19437/62500)⟩, ⟨137, false, (573731/1000000)⟩, ⟨237, true, (10221/31250)⟩, ⟨235, true, (408279/1000000)⟩, ⟨56, true, (319833/1000000)⟩, ⟨14, true, (6557/20000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨346, true, (146497/1000000)⟩, ⟨36, true, (2733/25000)⟩, ⟨569, true, (19437/62500)⟩, ⟨237, true, (10221/31250)⟩, ⟨235, true, (408279/1000000)⟩, ⟨56, true, (319833/1000000)⟩, ⟨14, true, (6557/20000)⟩, ⟨347, true, (52441/250000)⟩, ⟨146, false, (633579/1000000)⟩, ⟨157, true, (3709/31250)⟩, ⟨27, true, (122663/1000000)⟩, ⟨126, true, (97891/500000)⟩, ⟨67, true, (133833/1000000)⟩, ⟨236, true, (127353/1000000)⟩, ⟨56, false, (592557/1000000)⟩, ⟨478, true, (144037/1000000)⟩, ⟨568, true, (95469/500000)⟩, ⟨468, true, (70807/500000)⟩, ⟨456, true, (126223/1000000)⟩, ⟨78, false, (633107/1000000)⟩, ⟨123, true, (73337/200000)⟩, ⟨137, true, (159863/500000)⟩, ⟨247, true, (11853/125000)⟩, ⟨357, true, (140011/1000000)⟩, ⟨358, true, (1528/15625)⟩, ⟨38, true, (1528/15625)⟩, ⟨26, true, (25407/250000)⟩, ⟨345, false, (153/500)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨125, true, (215608054259/627500000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (26747/50000)⟩, ⟨245, true, (5275891581/31500500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (549118407/3150050000)⟩, ⟨24, true, (549118407/3150050000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 4, 5, 6, 7, 8, 10, 11, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 27, 36, 38, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 41, [60, 16, 59, 38, 14], ⟨578, true, (17361/125000)⟩⟩, ⟨.polynomial 11, [65, 51, 7, 21, 31], ⟨13, true, (210793/1000000)⟩⟩, ⟨.polynomial 42, [0, 43, 8, 23, 31], ⟨17, true, (70979/500000)⟩⟩, ⟨.polynomial 16, [41, 28, 49, 62, 26, 60, 22], ⟨356, true, (34219/250000)⟩⟩, ⟨.polynomial 17, [51, 26, 50, 58, 25, 57, 36], ⟨167, true, (133793/1000000)⟩⟩, ⟨.polynomial 43, [60, 52, 23, 25, 58, 53, 34], ⟨256, true, (144213/1000000)⟩⟩, ⟨.polynomial 21, [2, 47, 44, 56, 52, 51, 14], ⟨357, true, (140089/1000000)⟩⟩, ⟨.polynomial 44, [74, 25, 70, 60, 72, 7, 38], ⟨46, true, (67609/500000)⟩⟩]
def state32 : List Endpoint := [⟨46, true, (67609/500000)⟩, ⟨357, true, (140089/1000000)⟩, ⟨256, true, (144213/1000000)⟩, ⟨167, true, (133793/1000000)⟩, ⟨356, true, (34219/250000)⟩, ⟨17, true, (70979/500000)⟩, ⟨13, true, (210793/1000000)⟩, ⟨578, true, (17361/125000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 47, [75, 52, 12, 69, 73, 15, 44], ⟨247, true, (47453/500000)⟩⟩, ⟨.polynomial 48, [33, 21, 68, 55, 34, 47, 45], ⟨678, true, (1546/15625)⟩⟩, ⟨.polynomial 22, [61, 5, 55, 56, 60, 48, 38], ⟨467, true, (105593/1000000)⟩⟩, ⟨.polynomial 24, [47, 71, 4], ⟨37, false, (321703/500000)⟩⟩, ⟨.polynomial 25, [13, 24, 58], ⟨37, true, (336153/1000000)⟩⟩, ⟨.polynomial 26, [74, 10, 54], ⟨14, true, (163979/500000)⟩⟩, ⟨.polynomial 27, [6, 71, 31], ⟨48, true, (46229/125000)⟩⟩, ⟨.polynomial 29, [28, 68, 15], ⟨234, true, (7337/20000)⟩⟩]
def state33 : List Endpoint := [⟨234, true, (7337/20000)⟩, ⟨48, true, (46229/125000)⟩, ⟨14, true, (163979/500000)⟩, ⟨37, true, (336153/1000000)⟩, ⟨37, false, (321703/500000)⟩, ⟨467, true, (105593/1000000)⟩, ⟨678, true, (1546/15625)⟩, ⟨247, true, (47453/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 31, [44, 12, 63], ⟨156, false, (646619/1000000)⟩⟩, ⟨.polynomial 32, [64, 63, 12], ⟨137, true, (319793/1000000)⟩⟩, ⟨.polynomial 33, [59, 7, 13], ⟨146, true, (166193/500000)⟩⟩, ⟨.polynomial 34, [28, 57, 14], ⟨156, true, (345481/1000000)⟩⟩, ⟨.polynomial 35, [4], ⟨123, true, (7337/20000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [57, 14, 81, 8, 46, 54], ⟨78, false, (633029/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [10, 68, 34, 23, 84, 73, 66], ⟨456, true, (12623/100000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [11, 69, 35, 24, 8, 72, 38], ⟨468, true, (28337/200000)⟩⟩]
def state34 : List Endpoint := [⟨468, true, (28337/200000)⟩, ⟨456, true, (12623/100000)⟩, ⟨78, false, (633029/1000000)⟩, ⟨123, true, (7337/20000)⟩, ⟨156, true, (345481/1000000)⟩, ⟨146, true, (166193/500000)⟩, ⟨137, true, (319793/1000000)⟩, ⟨156, false, (646619/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [12, 70, 36, 25, 83, 48, 23], ⟨568, true, (23869/125000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [60, 66, 22, 86, 51, 78, 36], ⟨267, true, (2669/25000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [40, 64, 38, 86, 11, 69, 2], ⟨478, true, (18011/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [60, 2, 84, 32, 60], ⟨56, false, (592543/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [6, 18, 85, 40, 95, 31, 84], ⟨236, true, (31847/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [61, 29, 82, 0, 39, 16, 90], ⟨67, true, (133847/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [59, 11, 77, 30, 9, 84], ⟨126, true, (195877/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [60, 72, 13, 38, 98, 97, 95], ⟨27, true, (12267/100000)⟩⟩]
def state35 : List Endpoint := [⟨27, true, (12267/100000)⟩, ⟨126, true, (195877/1000000)⟩, ⟨67, true, (133847/1000000)⟩, ⟨236, true, (31847/250000)⟩, ⟨56, false, (592543/1000000)⟩, ⟨478, true, (18011/125000)⟩, ⟨267, true, (2669/25000)⟩, ⟨568, true, (23869/125000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [61, 73, 14, 39, 30, 18], ⟨17, true, (142023/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [62, 74, 15, 40, 81, 78], ⟨157, true, (59349/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [62, 14, 81, 30, 63, 79], ⟨146, false, (316757/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [0, 30, 24, 76, 77, 74, 37], ⟨579, true, (125001/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [19, 31, 74, 2, 87, 86, 36], ⟨347, true, (209777/1000000)⟩⟩, ⟨.polynomial 37, [98, 4, 78], ⟨14, true, (328023/1000000)⟩⟩, ⟨.polynomial 38, [98, 8, 76], ⟨56, true, (319847/1000000)⟩⟩, ⟨.polynomial 45, [10, 33, 35], ⟨235, true, (408477/1000000)⟩⟩]
def state36 : List Endpoint := [⟨235, true, (408477/1000000)⟩, ⟨56, true, (319847/1000000)⟩, ⟨14, true, (328023/1000000)⟩, ⟨347, true, (209777/1000000)⟩, ⟨579, true, (125001/1000000)⟩, ⟨146, false, (316757/500000)⟩, ⟨157, true, (59349/500000)⟩, ⟨17, true, (142023/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨235, true, (408477/1000000)⟩, ⟨56, true, (319847/1000000)⟩, ⟨14, true, (328023/1000000)⟩, ⟨347, true, (209777/1000000)⟩, ⟨579, true, (125001/1000000)⟩, ⟨146, false, (316757/500000)⟩, ⟨157, true, (59349/500000)⟩, ⟨27, true, (12267/100000)⟩, ⟨126, true, (195877/1000000)⟩, ⟨67, true, (133847/1000000)⟩, ⟨236, true, (31847/250000)⟩, ⟨56, false, (592543/1000000)⟩, ⟨478, true, (18011/125000)⟩, ⟨267, true, (2669/25000)⟩, ⟨568, true, (23869/125000)⟩, ⟨468, true, (28337/200000)⟩, ⟨456, true, (12623/100000)⟩, ⟨78, false, (633029/1000000)⟩, ⟨123, true, (7337/20000)⟩, ⟨137, true, (319793/1000000)⟩, ⟨247, true, (47453/500000)⟩, ⟨357, true, (140089/1000000)⟩, ⟨358, true, (1528/15625)⟩, ⟨38, true, (1528/15625)⟩, ⟨26, true, (25407/250000)⟩, ⟨345, false, (153/500)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨125, true, (215608054259/627500000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (26747/50000)⟩, ⟨245, true, (5275891581/31500500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (549118407/3150050000)⟩, ⟨24, true, (549118407/3150050000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 31, 33, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.polynomial 46, [10, 13, 44], ⟨237, true, (81787/250000)⟩⟩, ⟨.polynomial 2, [28, 4, 40], ⟨137, false, (286859/500000)⟩⟩, ⟨.polynomial 40, [38, 6, 37], ⟨569, true, (311001/1000000)⟩⟩, ⟨.polynomial 4, [64, 58, 26, 4, 34], ⟨36, true, (54661/500000)⟩⟩, ⟨.polynomial 8, [52, 48, 7, 49, 2], ⟨346, true, (73251/500000)⟩⟩, ⟨.polynomial 41, [63, 19, 62, 41, 16], ⟨578, true, (138893/1000000)⟩⟩, ⟨.polynomial 11, [68, 54, 8, 24, 34], ⟨13, true, (13183/62500)⟩⟩, ⟨.polynomial 42, [0, 46, 9, 26, 34], ⟨17, true, (142061/1000000)⟩⟩]
def state37 : List Endpoint := [⟨17, true, (142061/1000000)⟩, ⟨13, true, (13183/62500)⟩, ⟨578, true, (138893/1000000)⟩, ⟨346, true, (73251/500000)⟩, ⟨36, true, (54661/500000)⟩, ⟨569, true, (311001/1000000)⟩, ⟨137, false, (286859/500000)⟩, ⟨237, true, (81787/250000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 49, [1, 45, 64, 54, 40], ⟨139, true, (63757/500000)⟩⟩, ⟨.polynomial 16, [45, 32, 53, 66, 30, 64, 26], ⟨356, true, (27381/200000)⟩⟩, ⟨.polynomial 17, [55, 30, 54, 62, 29, 61, 40], ⟨167, true, (66907/500000)⟩⟩, ⟨.polynomial 43, [64, 56, 27, 29, 62, 57, 38], ⟨256, true, (1803/12500)⟩⟩, ⟨.polynomial 21, [2, 51, 48, 60, 56, 55, 17], ⟨357, true, (140107/1000000)⟩⟩, ⟨.polynomial 44, [78, 29, 74, 64, 76, 8, 42], ⟨46, true, (6761/50000)⟩⟩, ⟨.polynomial 47, [79, 56, 14, 73, 77, 17, 48], ⟨247, true, (9493/100000)⟩⟩, ⟨.polynomial 48, [37, 24, 72, 59, 38, 51, 49], ⟨678, true, (49473/500000)⟩⟩]
def state38 : List Endpoint := [⟨678, true, (49473/500000)⟩, ⟨247, true, (9493/100000)⟩, ⟨46, true, (6761/50000)⟩, ⟨357, true, (140107/1000000)⟩, ⟨256, true, (1803/12500)⟩, ⟨167, true, (66907/500000)⟩, ⟨356, true, (27381/200000)⟩, ⟨139, true, (63757/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 22, [65, 5, 59, 60, 64, 52, 42], ⟨467, true, (26399/250000)⟩⟩, ⟨.polynomial 24, [51, 75, 4], ⟨37, false, (160847/250000)⟩⟩, ⟨.polynomial 25, [14, 27, 62], ⟨37, true, (336169/1000000)⟩⟩, ⟨.polynomial 26, [78, 11, 58], ⟨14, true, (328061/1000000)⟩⟩, ⟨.polynomial 27, [6, 75, 35], ⟨48, true, (73981/200000)⟩⟩, ⟨.polynomial 29, [31, 72, 16], ⟨234, true, (36689/100000)⟩⟩, ⟨.polynomial 31, [48, 12, 67], ⟨156, false, (64659/100000)⟩⟩, ⟨.polynomial 32, [68, 67, 12], ⟨137, true, (159907/500000)⟩⟩]
def state39 : List Endpoint := [⟨137, true, (159907/500000)⟩, ⟨156, false, (64659/100000)⟩, ⟨234, true, (36689/100000)⟩, ⟨48, true, (73981/200000)⟩, ⟨14, true, (328061/1000000)⟩, ⟨37, true, (336169/1000000)⟩, ⟨37, false, (160847/250000)⟩, ⟨467, true, (26399/250000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 33, [63, 7, 13], ⟨146, true, (33241/100000)⟩⟩, ⟨.polynomial 34, [31, 61, 14], ⟨156, true, (43189/125000)⟩⟩, ⟨.polynomial 35, [4], ⟨123, true, (36689/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [61, 14, 85, 8, 50, 58], ⟨78, false, (633011/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [62, 15, 86, 9, 84, 19, 65], ⟨179, true, (48331/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [11, 73, 38, 25, 89, 78, 71], ⟨456, true, (15779/125000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [12, 74, 39, 26, 9, 77, 42], ⟨468, true, (70853/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [13, 75, 40, 27, 88, 53, 25], ⟨568, true, (38191/200000)⟩⟩]
def state40 : List Endpoint := [⟨568, true, (38191/200000)⟩, ⟨468, true, (70853/500000)⟩, ⟨456, true, (15779/125000)⟩, ⟨179, true, (48331/500000)⟩, ⟨78, false, (633011/1000000)⟩, ⟨123, true, (36689/100000)⟩, ⟨156, true, (43189/125000)⟩, ⟨146, true, (33241/100000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [65, 71, 24, 91, 56, 83, 40], ⟨267, true, (106771/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [44, 69, 42, 91, 12, 74, 2], ⟨478, true, (18013/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [65, 2, 89, 35, 65], ⟨56, false, (29627/50000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [7, 19, 90, 44, 100, 34, 89], ⟨236, true, (637/5000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [66, 31, 87, 0, 43, 17, 95], ⟨67, true, (133851/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [64, 12, 82, 32, 10, 89], ⟨126, true, (97951/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [65, 77, 14, 41, 103, 102, 100], ⟨27, true, (7667/62500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [66, 78, 15, 42, 32, 19], ⟨17, true, (71041/500000)⟩⟩]
def state41 : List Endpoint := [⟨17, true, (71041/500000)⟩, ⟨27, true, (7667/62500)⟩, ⟨126, true, (97951/500000)⟩, ⟨67, true, (133851/1000000)⟩, ⟨236, true, (637/5000)⟩, ⟨56, false, (29627/50000)⟩, ⟨478, true, (18013/125000)⟩, ⟨267, true, (106771/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨17, true, (71041/500000)⟩, ⟨27, true, (7667/62500)⟩, ⟨126, true, (97951/500000)⟩, ⟨67, true, (133851/1000000)⟩, ⟨236, true, (637/5000)⟩, ⟨56, false, (29627/50000)⟩, ⟨478, true, (18013/125000)⟩, ⟨267, true, (106771/1000000)⟩, ⟨468, true, (70853/500000)⟩, ⟨456, true, (15779/125000)⟩, ⟨179, true, (48331/500000)⟩, ⟨78, false, (633011/1000000)⟩, ⟨123, true, (36689/100000)⟩, ⟨156, true, (43189/125000)⟩, ⟨137, true, (159907/500000)⟩, ⟨156, false, (64659/100000)⟩, ⟨467, true, (26399/250000)⟩, ⟨678, true, (49473/500000)⟩, ⟨247, true, (9493/100000)⟩, ⟨357, true, (140107/1000000)⟩, ⟨256, true, (1803/12500)⟩, ⟨167, true, (66907/500000)⟩, ⟨356, true, (27381/200000)⟩, ⟨346, true, (73251/500000)⟩, ⟨36, true, (54661/500000)⟩, ⟨569, true, (311001/1000000)⟩, ⟨347, true, (209777/1000000)⟩, ⟨38, true, (1528/15625)⟩, ⟨26, true, (25407/250000)⟩, ⟨345, false, (153/500)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨125, true, (215608054259/627500000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (26747/50000)⟩, ⟨245, true, (5275891581/31500500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (549118407/3150050000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 16, 17, 23, 24, 25, 27, 28, 29, 30, 35, 36, 37, 43, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 105] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [31, 43, 14, 26, 50, 47], ⟨157, true, (118701/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [31, 14, 50, 23, 32, 48], ⟨146, false, (126697/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [0, 23, 18, 45, 46, 43, 27], ⟨579, true, (31251/250000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [18, 24, 43, 2, 56, 55, 26], ⟨347, true, (104891/500000)⟩⟩, ⟨.polynomial 50, [28, 7, 52], ⟨37, true, (336173/1000000)⟩⟩, ⟨.polynomial 37, [68, 5, 48], ⟨14, true, (164041/500000)⟩⟩, ⟨.polynomial 45, [10, 26, 28], ⟨235, true, (81709/200000)⟩⟩, ⟨.polynomial 46, [11, 14, 55], ⟨237, true, (327171/1000000)⟩⟩]
def state42 : List Endpoint := [⟨237, true, (327171/1000000)⟩, ⟨235, true, (81709/200000)⟩, ⟨14, true, (164041/500000)⟩, ⟨37, true, (336173/1000000)⟩, ⟨347, true, (104891/500000)⟩, ⟨579, true, (31251/250000)⟩, ⟨146, false, (126697/200000)⟩, ⟨157, true, (118701/1000000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 2, [39, 4, 51], ⟨137, false, (573713/1000000)⟩⟩, ⟨.polynomial 40, [49, 6, 48], ⟨569, true, (77751/250000)⟩⟩, ⟨.polynomial 8, [62, 58, 6, 59, 1], ⟨346, true, (18313/125000)⟩⟩, ⟨.polynomial 11, [76, 63, 5, 23, 43], ⟨13, true, (210967/1000000)⟩⟩, ⟨.polynomial 42, [0, 55, 6, 26, 43], ⟨17, true, (71047/500000)⟩⟩, ⟨.polynomial 16, [53, 40, 61, 74, 32, 72, 24], ⟨356, true, (136911/1000000)⟩⟩, ⟨.polynomial 17, [63, 32, 62, 70, 28, 69, 48], ⟨167, true, (133821/1000000)⟩⟩, ⟨.polynomial 21, [1, 58, 55, 67, 63, 62, 13], ⟨357, true, (28023/200000)⟩⟩]
def state43 : List Endpoint := [⟨357, true, (28023/200000)⟩, ⟨167, true, (133821/1000000)⟩, ⟨356, true, (136911/1000000)⟩, ⟨17, true, (71047/500000)⟩, ⟨13, true, (210967/1000000)⟩, ⟨346, true, (18313/125000)⟩, ⟨569, true, (77751/250000)⟩, ⟨137, false, (573713/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 44, [83, 25, 80, 71, 82, 5, 49], ⟨46, true, (135221/1000000)⟩⟩, ⟨.polynomial 47, [84, 63, 10, 80, 83, 13, 55], ⟨247, true, (47469/500000)⟩⟩, ⟨.polynomial 22, [71, 3, 65, 66, 70, 58, 48], ⟨467, true, (105597/1000000)⟩⟩, ⟨.polynomial 24, [57, 81, 3], ⟨37, false, (32169/50000)⟩⟩, ⟨.polynomial 26, [83, 7, 63], ⟨14, true, (164047/500000)⟩⟩, ⟨.polynomial 27, [4, 80, 29], ⟨48, true, (369927/1000000)⟩⟩, ⟨.polynomial 29, [26, 77, 11], ⟨234, true, (45863/125000)⟩⟩, ⟨.polynomial 31, [53, 9, 72], ⟨156, false, (80823/125000)⟩⟩]
def state44 : List Endpoint := [⟨156, false, (80823/125000)⟩, ⟨234, true, (45863/125000)⟩, ⟨48, true, (369927/1000000)⟩, ⟨14, true, (164047/500000)⟩, ⟨37, false, (32169/50000)⟩, ⟨467, true, (105597/1000000)⟩, ⟨247, true, (47469/500000)⟩, ⟨46, true, (135221/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 32, [73, 72, 9], ⟨137, true, (319821/1000000)⟩⟩, ⟨.polynomial 33, [68, 6, 10], ⟨146, true, (166209/500000)⟩⟩, ⟨.polynomial 34, [25, 66, 11], ⟨156, true, (172761/500000)⟩⟩, ⟨.polynomial 35, [4], ⟨123, true, (45863/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [66, 12, 90, 23, 55, 63], ⟨78, false, (633003/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [9, 77, 32, 53, 7, 80, 35], ⟨468, true, (141713/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [67, 73, 17, 93, 58, 85, 32], ⟨267, true, (53387/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [36, 71, 34, 93, 9, 76, 1], ⟨478, true, (144109/1000000)⟩⟩]
def state45 : List Endpoint := [⟨478, true, (144109/1000000)⟩, ⟨267, true, (53387/500000)⟩, ⟨468, true, (141713/1000000)⟩, ⟨78, false, (633003/1000000)⟩, ⟨123, true, (45863/125000)⟩, ⟨156, true, (172761/500000)⟩, ⟨146, true, (166209/500000)⟩, ⟨137, true, (319821/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨478, true, (144109/1000000)⟩, ⟨267, true, (53387/500000)⟩, ⟨468, true, (141713/1000000)⟩, ⟨78, false, (633003/1000000)⟩, ⟨123, true, (45863/125000)⟩, ⟨156, true, (172761/500000)⟩, ⟨146, true, (166209/500000)⟩, ⟨137, true, (319821/1000000)⟩, ⟨156, false, (80823/125000)⟩, ⟨14, true, (164047/500000)⟩, ⟨467, true, (105597/1000000)⟩, ⟨247, true, (47469/500000)⟩, ⟨46, true, (135221/1000000)⟩, ⟨357, true, (28023/200000)⟩, ⟨167, true, (133821/1000000)⟩, ⟨356, true, (136911/1000000)⟩, ⟨13, true, (210967/1000000)⟩, ⟨346, true, (18313/125000)⟩, ⟨569, true, (77751/250000)⟩, ⟨237, true, (327171/1000000)⟩, ⟨37, true, (336173/1000000)⟩, ⟨347, true, (104891/500000)⟩, ⟨27, true, (7667/62500)⟩, ⟨67, true, (133851/1000000)⟩, ⟨456, true, (15779/125000)⟩, ⟨179, true, (48331/500000)⟩, ⟨678, true, (49473/500000)⟩, ⟨38, true, (1528/15625)⟩, ⟨26, true, (25407/250000)⟩, ⟨345, false, (153/500)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨125, true, (215608054259/627500000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (26747/50000)⟩, ⟨245, true, (5275891581/31500500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 13, 14, 15, 16, 17, 18, 20, 21, 22, 24, 27, 28, 33, 35, 41, 42, 49, 59, 60, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [3, 26, 55, 23, 62, 19, 54], ⟨236, true, (31851/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [34, 18, 52, 0, 23, 21, 60], ⟨67, true, (33463/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [33, 8, 47, 19, 6, 54], ⟨126, true, (195911/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [34, 45, 10, 24, 19, 12], ⟨17, true, (142101/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [35, 46, 11, 25, 50, 47], ⟨157, true, (59351/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [35, 10, 50, 20, 36, 48], ⟨146, false, (633479/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [14, 20, 45, 1, 55, 54, 23], ⟨347, true, (209783/1000000)⟩⟩, ⟨.polynomial 37, [66, 3, 49], ⟨14, true, (328101/1000000)⟩⟩]
def state46 : List Endpoint := [⟨14, true, (328101/1000000)⟩, ⟨347, true, (209783/1000000)⟩, ⟨146, false, (633479/1000000)⟩, ⟨157, true, (59351/500000)⟩, ⟨17, true, (142101/1000000)⟩, ⟨126, true, (195911/1000000)⟩, ⟨67, true, (33463/250000)⟩, ⟨236, true, (31851/250000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 51, [20, 63, 10], ⟨48, true, (184967/500000)⟩⟩, ⟨.polynomial 38, [67, 7, 48], ⟨56, true, (79963/250000)⟩⟩, ⟨.polynomial 52, [8, 65, 36], ⟨78, true, (162899/500000)⟩⟩, ⟨.polynomial 46, [10, 12, 55], ⟨237, true, (163589/500000)⟩⟩, ⟨.polynomial 2, [43, 5, 54], ⟨137, false, (35857/62500)⟩⟩, ⟨.polynomial 4, [73, 68, 40, 3, 47], ⟨36, true, (109323/1000000)⟩⟩, ⟨.polynomial 8, [62, 58, 7, 59, 1], ⟨346, true, (29301/200000)⟩⟩, ⟨.polynomial 11, [76, 63, 7, 19, 47], ⟨13, true, (10549/50000)⟩⟩]
def state47 : List Endpoint := [⟨13, true, (10549/50000)⟩, ⟨346, true, (29301/200000)⟩, ⟨36, true, (109323/1000000)⟩, ⟨137, false, (35857/62500)⟩, ⟨237, true, (163589/500000)⟩, ⟨78, true, (162899/500000)⟩, ⟨56, true, (79963/250000)⟩, ⟨48, true, (184967/500000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 42, [0, 58, 8, 23, 47], ⟨17, true, (28421/200000)⟩⟩, ⟨.polynomial 16, [56, 44, 61, 74, 30, 72, 20], ⟨356, true, (68457/500000)⟩⟩, ⟨.polynomial 17, [63, 29, 62, 70, 25, 69, 51], ⟨167, true, (133823/1000000)⟩⟩, ⟨.polynomial 43, [72, 64, 43, 23, 70, 65, 50], ⟨256, true, (18031/125000)⟩⟩, ⟨.polynomial 21, [2, 62, 59, 68, 64, 63, 14], ⟨357, true, (35029/250000)⟩⟩, ⟨.polynomial 24, [58, 79, 0], ⟨37, false, (643379/1000000)⟩⟩, ⟨.polynomial 25, [8, 20, 66], ⟨37, true, (13447/40000)⟩⟩, ⟨.polynomial 26, [82, 6, 65], ⟨14, true, (65621/200000)⟩⟩]
def state48 : List Endpoint := [⟨14, true, (65621/200000)⟩, ⟨37, true, (13447/40000)⟩, ⟨37, false, (643379/1000000)⟩, ⟨357, true, (35029/250000)⟩, ⟨256, true, (18031/125000)⟩, ⟨167, true, (133823/1000000)⟩, ⟨356, true, (68457/500000)⟩, ⟨17, true, (28421/200000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 29, [23, 75, 9], ⟨234, true, (366909/1000000)⟩⟩, ⟨.polynomial 31, [55, 7, 70], ⟨156, false, (646581/1000000)⟩⟩, ⟨.polynomial 32, [71, 70, 7], ⟨137, true, (319823/1000000)⟩⟩, ⟨.polynomial 33, [69, 37, 8], ⟨146, true, (16621/50000)⟩⟩, ⟨.polynomial 34, [23, 67, 9], ⟨156, true, (13821/40000)⟩⟩, ⟨.polynomial 35, [4], ⟨123, true, (366909/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [67, 9, 88, 7, 57, 64], ⟨78, false, (316501/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [9, 75, 29, 17, 22, 78, 31], ⟨468, true, (28343/200000)⟩⟩]
def state49 : List Endpoint := [⟨468, true, (28343/200000)⟩, ⟨78, false, (316501/500000)⟩, ⟨123, true, (366909/1000000)⟩, ⟨156, true, (13821/40000)⟩, ⟨146, true, (16621/50000)⟩, ⟨137, true, (319823/1000000)⟩, ⟨156, false, (646581/1000000)⟩, ⟨234, true, (366909/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨468, true, (28343/200000)⟩, ⟨78, false, (316501/500000)⟩, ⟨123, true, (366909/1000000)⟩, ⟨156, true, (13821/40000)⟩, ⟨146, true, (16621/50000)⟩, ⟨137, true, (319823/1000000)⟩, ⟨156, false, (646581/1000000)⟩, ⟨14, true, (65621/200000)⟩, ⟨256, true, (18031/125000)⟩, ⟨356, true, (68457/500000)⟩, ⟨17, true, (28421/200000)⟩, ⟨13, true, (10549/50000)⟩, ⟨346, true, (29301/200000)⟩, ⟨237, true, (163589/500000)⟩, ⟨78, true, (162899/500000)⟩, ⟨347, true, (209783/1000000)⟩, ⟨126, true, (195911/1000000)⟩, ⟨67, true, (33463/250000)⟩, ⟨46, true, (135221/1000000)⟩, ⟨569, true, (77751/250000)⟩, ⟨456, true, (15779/125000)⟩, ⟨179, true, (48331/500000)⟩, ⟨678, true, (49473/500000)⟩, ⟨26, true, (25407/250000)⟩, ⟨345, false, (153/500)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨125, true, (215608054259/627500000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (26747/50000)⟩, ⟨245, true, (5275891581/31500500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 8, 12, 14, 15, 16, 17, 20, 21, 25, 29, 30, 44, 50, 56, 57, 58, 60, 61, 62, 63, 64, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 91, 93, 94] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [29, 34, 10, 49, 23, 42, 16], ⟨267, true, (4271/40000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [2, 23, 47, 18, 52, 14, 46], ⟨236, true, (25481/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [28, 6, 39, 14, 4, 45], ⟨126, true, (195913/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [29, 37, 8, 18, 14, 10], ⟨17, true, (142107/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [29, 7, 41, 13, 30, 39], ⟨146, false, (158369/250000)⟩⟩, ⟨.polynomial 37, [54, 1, 39], ⟨14, true, (328107/1000000)⟩⟩, ⟨.polynomial 51, [24, 52, 6], ⟨48, true, (23121/62500)⟩⟩, ⟨.polynomial 53, [5, 49, 19], ⟨234, true, (36691/100000)⟩⟩]
def state50 : List Endpoint := [⟨234, true, (36691/100000)⟩, ⟨48, true, (23121/62500)⟩, ⟨14, true, (328107/1000000)⟩, ⟨146, false, (158369/250000)⟩, ⟨17, true, (142107/1000000)⟩, ⟨126, true, (195913/1000000)⟩, ⟨236, true, (25481/200000)⟩, ⟨267, true, (4271/40000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 46, [6, 7, 44], ⟨237, true, (16359/50000)⟩⟩, ⟨.polynomial 54, [50, 28, 17, 41, 15], ⟨259, true, (186017/1000000)⟩⟩, ⟨.polynomial 11, [60, 50, 4, 12, 37], ⟨13, true, (42197/200000)⟩⟩, ⟨.polynomial 42, [0, 45, 5, 16, 37], ⟨17, true, (142109/1000000)⟩⟩, ⟨.polynomial 49, [1, 44, 59, 50, 40], ⟨139, true, (63761/500000)⟩⟩, ⟨.polynomial 43, [57, 50, 33, 15, 55, 51, 39], ⟨256, true, (144249/1000000)⟩⟩, ⟨.polynomial 55, [0, 1, 33, 16, 4, 51, 39], ⟨269, true, (170913/1000000)⟩⟩, ⟨.polynomial 56, [58, 45, 12, 48, 57, 36, 10], ⟨279, true, (60743/500000)⟩⟩]
def state51 : List Endpoint := [⟨279, true, (60743/500000)⟩, ⟨269, true, (170913/1000000)⟩, ⟨256, true, (144249/1000000)⟩, ⟨139, true, (63761/500000)⟩, ⟨17, true, (142109/1000000)⟩, ⟨13, true, (42197/200000)⟩, ⟨259, true, (186017/1000000)⟩, ⟨237, true, (16359/50000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨279, true, (60743/500000)⟩, ⟨269, true, (170913/1000000)⟩, ⟨17, true, (142109/1000000)⟩, ⟨237, true, (16359/50000)⟩, ⟨234, true, (36691/100000)⟩, ⟨48, true, (23121/62500)⟩, ⟨126, true, (195913/1000000)⟩, ⟨236, true, (25481/200000)⟩, ⟨156, true, (13821/40000)⟩, ⟨146, true, (16621/50000)⟩, ⟨78, true, (162899/500000)⟩, ⟨569, true, (77751/250000)⟩, ⟨26, true, (25407/250000)⟩, ⟨345, false, (153/500)⟩, ⟨14, false, (189/251)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 1, 4, 7, 8, 9, 13, 14, 19, 20, 30, 35, 39, 40, 45, 47, 48, 50, 52, 55, 56, 58, 62, 64, 65] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.polynomial 26, [24, 2, 17], ⟨14, true, (328109/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [15, 18, 3, 25, 13, 22, 7], ⟨267, true, (13347/125000)⟩⟩]
def state52 : List Endpoint := [⟨267, true, (13347/125000)⟩, ⟨14, true, (328109/1000000)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-23121/62500),[])]
def factor1 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-347/500),[])]
def factor2 : Polynomial := [(1,[5]), (-1,[0]), ((-328109/1000000),[])]
def factor3 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-36691/100000),[])]
def factor4 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor5 : Polynomial := [((-347/500),[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])]
def factor6 : Polynomial := [(1,[5]), (-1,[2, 5]), (1,[2, 3]), ((-347/500),[])]
def factor7 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-25481/200000),[])]
def factor9 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-77751/250000),[])]
def factor10 : Polynomial := [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6]), ((-13821/40000),[])]
def factor11 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-16359/50000),[])]
def factor12 : Polynomial := [(1,[6, 9]), (-1,[1, 9]), (-1,[7, 8]), (1,[1, 7]), ((-13347/125000),[])]
def factor13 : Polynomial := [(-1,[6, 9]), (1,[2, 9]), (1,[7, 8]), (-1,[2, 7]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[6, 9]), (1,[6]), (1,[4, 9]), (1,[7, 8]), (-1,[4, 7]), (-1,[8]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-170913/1000000),[])]
def factor16 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-60743/500000),[])]
def factor17 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-16621/50000),[])]
def factor18 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor19 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor20 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-162899/500000),[])]
def factor21 : Polynomial := [(1,[5]),(-1,[3])]
def factor22 : Polynomial := [(1,[9]), (-1,[7]), ((-62/251),[])]
def factor23 : Polynomial := [(1,[4]),(-1,[3])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state52, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨48, true, (23121/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((23121/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨58, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (328109/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((328109/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨234, true, (36691/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((36691/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨345, false, (153/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,5)) ≤ (((153/500):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,1)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (25481/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((25481/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (77751/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((77751/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨156, true, (13821/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,6) true hs (by decide) (by decide +kernel)
    change (((13821/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,6)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (16359/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((16359/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨267, true, (13347/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) true hs (by decide) (by decide +kernel)
    change (((13347/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨367, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨567, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (170913/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((170913/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (60743/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((60743/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, true, (16621/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((16621/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (162899/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((162899/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.bc_separation.1 (Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel))
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]

def terminalBox : Box := [((31/251),(274193/500000)), ((31/251),(114471/250000)), ((135529/250000),(220/251)), ((539861/1000000),(220/251)), ((539861/1000000),(220/251)), ((539861/1000000),(220/251)), ((89223/200000),(2851/4000)), ((43301/200000),(24157/50000)), ((244991/1000000),(178137/250000)), ((115879/250000),(156699/200000)), ((35637/50000),1), ((31/251),(92309/200000)), ((31/251),(9591/20000)), ((710803/1000000),1)]

def box0 : Box := [((31/251),(274193/500000)), ((31/251),(114471/250000)), ((135529/250000),(220/251)), ((539861/1000000),(220/251)), ((107069/200000),(220/251)), ((26747/50000),(220/251)), ((8067/31250),(91949/125000)), ((31/251),(4697/8000)), ((113017/500000),(147117/200000)), ((370523/1000000),(156699/200000)), ((35637/50000),1), ((31/251),(92931/200000)), ((31/251),(521797/1000000)), ((35259/50000),1)]
def cutGroup0 : List Cut := [⟨0,11,false,(506559/1000000)⟩, ⟨1,11,false,(92931/200000)⟩, ⟨2,0,false,(274193/500000)⟩, ⟨3,1,false,(114471/250000)⟩, ⟨3,2,true,(135529/250000)⟩, ⟨4,10,true,(35637/50000)⟩, ⟨5,4,true,(107069/200000)⟩, ⟨6,3,true,(539861/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRppmmm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(274193/500000)), ((31/251),(114471/250000)), ((135529/250000),(220/251)), ((539861/1000000),(220/251)), ((107069/200000),(220/251)), ((26747/50000),(220/251)), ((35241/125000),(363683/500000)), ((169199/1000000),(292967/500000)), ((113017/500000),(147117/200000)), ((108627/250000),(156699/200000)), ((35637/50000),1), ((31/251),(92931/200000)), ((31/251),(62769/125000)), ((28263/40000),1)]
def cutGroup1 : List Cut := [⟨7,13,true,(28263/40000)⟩, ⟨8,7,true,(169199/1000000)⟩, ⟨9,7,false,(293487/500000)⟩, ⟨9,12,false,(62769/125000)⟩, ⟨10,7,false,(292967/500000)⟩, ⟨11,9,true,(108627/250000)⟩, ⟨12,6,true,(35241/125000)⟩, ⟨13,6,false,(363683/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(274193/500000)), ((31/251),(114471/250000)), ((135529/250000),(220/251)), ((539861/1000000),(220/251)), ((107069/200000),(220/251)), ((26747/50000),(220/251)), ((89223/200000),(363683/500000)), ((43301/200000),(124439/250000)), ((244991/1000000),(181423/250000)), ((449303/1000000),(156699/200000)), ((35637/50000),1), ((31/251),(92931/200000)), ((31/251),(62769/125000)), ((28263/40000),1)]
def cutGroup2 : List Cut := [⟨14,8,false,(181423/250000)⟩, ⟨15,6,true,(147209/500000)⟩, ⟨16,8,true,(244991/1000000)⟩, ⟨17,7,false,(21763/40000)⟩, ⟨18,7,true,(43301/200000)⟩, ⟨19,6,true,(89223/200000)⟩, ⟨19,7,false,(124439/250000)⟩, ⟨20,9,true,(449303/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(274193/500000)), ((31/251),(114471/250000)), ((135529/250000),(220/251)), ((539861/1000000),(220/251)), ((539861/1000000),(220/251)), ((539861/1000000),(220/251)), ((89223/200000),(179031/250000)), ((43301/200000),(124439/250000)), ((244991/1000000),(17837/25000)), ((115879/250000),(156699/200000)), ((35637/50000),1), ((31/251),(92309/200000)), ((31/251),(9591/20000)), ((710803/1000000),1)]
def cutGroup3 : List Cut := [⟨21,5,true,(539861/1000000)⟩, ⟨22,9,true,(115879/250000)⟩, ⟨23,4,true,(539861/1000000)⟩, ⟨1,11,false,(92309/200000)⟩, ⟨7,13,true,(710803/1000000)⟩, ⟨9,12,false,(9591/20000)⟩, ⟨13,6,false,(179031/250000)⟩, ⟨14,8,false,(17837/25000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def cutGroup4 : List Cut := [⟨19,7,false,(243257/500000)⟩, ⟨13,6,false,(2851/4000)⟩, ⟨14,8,false,(178137/250000)⟩, ⟨19,7,false,(24157/50000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state52, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  have hbox := refineBox_sound hbox hf cutCheck4
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRppmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP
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
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hkept24 := retain_endpoints hstate23 retainChecked24
  have hstate24 := replayWithCorners_sound hs hx hr hkept24 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hkept28 := retain_endpoints hstate27 retainChecked28
  have hstate28 := replayWithCorners_sound hs hx hr hkept28 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hkept32 := retain_endpoints hstate31 retainChecked32
  have hstate32 := replayWithCorners_sound hs hx hr hkept32 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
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
  have hkept50 := retain_endpoints hstate49 retainChecked50
  have hstate50 := replayWithCorners_sound hs hx hr hkept50 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hkept52 := retain_endpoints hstate51 retainChecked52
  have hstate52 := replayWithCorners_sound hs hx hr hkept52 checked52
  exact coordinate_bounds p hbox hs hstate52


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (7,9,4) false, Bracket.fact (5,6,2) false, Bracket.fact (7,8,5) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,4) false, Bracket.fact (2,6,8) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((1160837168211/25100000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-7525179133013/125500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-4041849529741/50200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((63594736569/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,7,8) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-1114674901521/12550000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,1,6) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-402182287259/15687500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,1,7) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-73867227/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,7,8) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-1572470679/20000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (4,6,9) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((780383288753/12550000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (5,6,8) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  let tb15 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,4) false) :: (Bracket.fact (2,6,8) false) :: tb9
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨4, .hull 5, .central true, .hull 4, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht9 (by rfl)
  exact ht15

def seeds : List Endpoint := [⟨469, false, (8150874617/12600200000)⟩, ⟨146, false, (33131449/50200000)⟩, ⟨139, false, (3324241119601/5020000000000)⟩, ⟨137, false, (37538343958207/62750000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨78, false, (33131449/50200000)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (307615355007/502000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26333495733/31500500000)⟩, ⟨25, false, (21568551627347/31375000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (539861/1000000)⟩, ⟨245, true, (2759551149/15750250000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (11020658441/63001000000)⟩, ⟨24, true, (11020658441/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,6,9) false (8150874617/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 false
              [(-1,[6, 13]), (1,[3, 6]), (1,[13]), (1,[7, 12]), (-1,[7]), (-1,[3, 12])] ((8150874617/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,6) true (33131449/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 true
              [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6])] ((33131449/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (3324241119601/5020000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((3324241119601/5020000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,7) false (37538343958207/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 7 false
              [(1,[2, 9]), (1,[5, 8]), (-1,[2, 5])] ((37538343958207/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,7,8) false (33131449/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 8 false
              [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10])] ((33131449/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,6) false (307615355007/502000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 6 false
              [(-1,[4, 7]), (1,[0, 4]), (1,[6]), (-1,[0, 6])] ((307615355007/502000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (26333495733/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((26333495733/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (21568551627347/31375000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((21568551627347/31375000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (539861/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-539861/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (2759551149/15750250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-2759551149/15750250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (11020658441/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-11020658441/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,4) true (11020658441/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-11020658441/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (1,[36, 58]), (-1,[38, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,0,2,4,1⟩
def clause : Clause := [[(-1,[23, 134]), (1,[34, 123]), (-1,[13, 234])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,4,5,1,7⟩
def clause : Clause := [[(-1,[345, 137]), (-1,[134, 357]), (1,[347, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,4,1,6,7⟩
def clause : Clause := [[(-1,[134, 367]), (1,[346, 137]), (-1,[347, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,5,1,6,7⟩
def clause : Clause := [[(-1,[135, 367]), (1,[356, 137]), (-1,[357, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,0,3,6,7⟩
def clause : Clause := [[(-1,[35, 567]), (1,[56, 357]), (-1,[57, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,0,3,6,8⟩
def clause : Clause := [[(1,[35, 568]), (-1,[56, 358]), (-1,[58, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,0,6,7,8⟩
def clause : Clause := [[(1,[56, 578]), (-1,[57, 568]), (-1,[58, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,0,2,3,4⟩
def clause : Clause := [[(-1,[12, 134]), (1,[13, 124]), (-1,[14, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(1,[134, 157]), (-1,[135, 147]), (-1,[137, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨7,0,3,4,1⟩
def clause : Clause := [[(-1,[37, 147]), (-1,[47, 137]), (1,[17, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 8 3 5 6 7
def clause : Clause := [[(1,[356, 78]), (-1,[567, 38]), (-1,[367, 58]), (-1,[357, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 4 3 1 6 7
def clause : Clause := [[(-1,[136, 247]), (1,[167, 234]), (-1,[367, 124]), (-1,[137, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 6 0 4 5 8
def clause : Clause := [[(-1,[45, 268]), (-1,[458, 26]), (-1,[58, 246]), (1,[48, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 5 0 2 4 6
def clause : Clause := [[(-1,[24, 356]), (-1,[246, 35]), (1,[46, 235]), (-1,[26, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 4 1 3 5 6 7
def clause : Clause := [[(-1,[356, 147]), (-1,[567, 134]), (-1,[367, 145]), (1,[357, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 6 7 3 4 5 1
def clause : Clause := [[(-1,[345, 167]), (-1,[145, 367]), (1,[135, 467]), (-1,[134, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (3,5,1,6)
def clause : Clause := [[(1,[135]), (-1,[136]), (-1,[356]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(-1,[136]), (-1,[367]), (1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C33

namespace C34
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C34

namespace C35
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.plucker ⟨1,0,3,4,7⟩
def clause : Clause := [[(-1,[13, 147]), (-1,[14, 137]), (1,[17, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (-1,[456, 123]), (1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 4 6 0 2 3 5
def clause : Clause := [[(-1,[23, 456]), (1,[235, 46]), (-1,[35, 246]), (-1,[25, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 4 7 0 2 3 5
def clause : Clause := [[(-1,[23, 457]), (-1,[235, 47]), (1,[35, 247]), (-1,[25, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 6 7 0 3 5 8
def clause : Clause := [[(1,[35, 678]), (-1,[358, 67]), (-1,[58, 367]), (-1,[38, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.six 7 9 2 4 1 6
def clause : Clause := [[(-1,[124, 679]), (1,[146, 279]), (-1,[126, 479]), (-1,[246, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    signed_clause hs C33.terms (by simpa [C33.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C34.terms (by simpa [C34.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [5, 28, 23], ⟨347, false, (100899/200000)⟩⟩, ⟨.polynomial 1, [63, 51, 60, 57, 18], ⟨13, true, (26617/250000)⟩⟩, ⟨.polynomial 2, [58, 46, 56, 51, 12], ⟨36, true, (103239/1000000)⟩⟩, ⟨.polynomial 3, [65, 37, 1, 46, 19], ⟨123, true, (112739/1000000)⟩⟩, ⟨.polynomial 4, [66, 34, 60, 45, 11], ⟨38, true, (243/2500)⟩⟩, ⟨.polynomial 5, [40, 33, 39, 36, 9], ⟨347, true, (2259/20000)⟩⟩, ⟨.polynomial 6, [40, 33, 0, 35, 9], ⟨346, true, (125449/1000000)⟩⟩, ⟨.polynomial 7, [39, 34, 38, 36, 10], ⟨356, true, (122347/1000000)⟩⟩]
def state0 : List Endpoint := [⟨356, true, (122347/1000000)⟩, ⟨346, true, (125449/1000000)⟩, ⟨347, true, (2259/20000)⟩, ⟨38, true, (243/2500)⟩, ⟨123, true, (112739/1000000)⟩, ⟨36, true, (103239/1000000)⟩, ⟨13, true, (26617/250000)⟩, ⟨347, false, (100899/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [64, 27, 56, 0, 19], ⟨357, true, (61947/500000)⟩⟩, ⟨.polynomial 9, [58, 39, 56, 1, 24], ⟨568, true, (31619/250000)⟩⟩, ⟨.polynomial 10, [58, 0, 57, 29, 21], ⟨578, true, (124521/1000000)⟩⟩, ⟨.polynomial 11, [70, 45, 63, 7, 17], ⟨13, true, (54761/500000)⟩⟩, ⟨.polynomial 12, [0, 32, 58, 44, 14], ⟨15, true, (112847/1000000)⟩⟩, ⟨.polynomial 13, [45, 36, 41, 39, 18], ⟨157, true, (2259/20000)⟩⟩, ⟨.polynomial 14, [69, 37, 65, 42, 13], ⟨17, true, (102863/1000000)⟩⟩, ⟨.polynomial 15, [10, 39, 62, 48, 28], ⟨358, true, (97719/1000000)⟩⟩]
def state1 : List Endpoint := [⟨358, true, (97719/1000000)⟩, ⟨17, true, (102863/1000000)⟩, ⟨157, true, (2259/20000)⟩, ⟨15, true, (112847/1000000)⟩, ⟨13, true, (54761/500000)⟩, ⟨578, true, (124521/1000000)⟩, ⟨568, true, (31619/250000)⟩, ⟨357, true, (61947/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [35, 11, 43, 63, 7, 60, 25], ⟨356, true, (128947/1000000)⟩⟩, ⟨.polynomial 17, [46, 54, 44, 56, 45, 55, 25], ⟨167, true, (128491/1000000)⟩⟩, ⟨.polynomial 18, [71, 54, 42, 76, 65, 56, 31], ⟨256, true, (131659/1000000)⟩⟩, ⟨.polynomial 19, [80, 2, 57, 75, 77, 54, 26], ⟨46, true, (32731/250000)⟩⟩, ⟨.polynomial 20, [3, 43, 39, 54, 47, 46, 21], ⟨357, true, (66683/500000)⟩⟩, ⟨.polynomial 21, [56, 3, 47, 48, 55, 40, 25], ⟨467, true, (52423/500000)⟩⟩, ⟨.polynomial 22, [19, 2, 15], ⟨34, true, (89903/250000)⟩⟩, ⟨.polynomial 23, [38, 71, 2], ⟨37, false, (650129/1000000)⟩⟩]
def state2 : List Endpoint := [⟨37, false, (650129/1000000)⟩, ⟨34, true, (89903/250000)⟩, ⟨467, true, (52423/500000)⟩, ⟨357, true, (66683/500000)⟩, ⟨46, true, (32731/250000)⟩, ⟨256, true, (131659/1000000)⟩, ⟨167, true, (128491/1000000)⟩, ⟨356, true, (128947/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [21, 69, 51], ⟨37, true, (289239/1000000)⟩⟩, ⟨.polynomial 25, [76, 10, 48], ⟨14, true, (288863/1000000)⟩⟩, ⟨.polynomial 26, [6, 70, 48], ⟨48, true, (79231/250000)⟩⟩, ⟨.polynomial 27, [69, 65, 20], ⟨234, true, (311449/1000000)⟩⟩, ⟨.polynomial 28, [70, 9, 11], ⟨235, true, (176803/500000)⟩⟩, ⟨.polynomial 29, [33, 12, 58], ⟨156, false, (163637/250000)⟩⟩, ⟨.polynomial 30, [59, 57, 12], ⟨137, true, (314491/1000000)⟩⟩, ⟨.polynomial 31, [54, 9, 13], ⟨146, true, (326337/1000000)⟩⟩]
def state3 : List Endpoint := [⟨146, true, (326337/1000000)⟩, ⟨137, true, (314491/1000000)⟩, ⟨156, false, (163637/250000)⟩, ⟨235, true, (176803/500000)⟩, ⟨234, true, (311449/1000000)⟩, ⟨48, true, (79231/250000)⟩, ⟨14, true, (288863/1000000)⟩, ⟨37, true, (289239/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [18, 51, 14], ⟨156, true, (334441/1000000)⟩⟩, ⟨.polynomial 33, [5], ⟨123, true, (311449/1000000)⟩⟩, ⟨.polynomial 34, [21], ⟨13, true, (112847/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [50, 14, 83, 10, 30, 45], ⟨78, false, (127963/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [51, 15, 84, 11, 9, 69, 60], ⟨478, true, (127071/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [13, 64, 82, 34, 90, 72, 62], ⟨456, true, (12397/100000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [14, 65, 83, 35, 11, 71, 1], ⟨468, true, (65221/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [15, 66, 84, 36, 86, 23, 28], ⟨568, true, (23409/125000)⟩⟩]
def state4 : List Endpoint := [⟨568, true, (23409/125000)⟩, ⟨468, true, (65221/500000)⟩, ⟨456, true, (12397/100000)⟩, ⟨478, true, (127071/1000000)⟩, ⟨78, false, (127963/200000)⟩, ⟨13, true, (112847/1000000)⟩, ⟨123, true, (311449/1000000)⟩, ⟨156, true, (334441/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨568, true, (23409/125000)⟩, ⟨468, true, (65221/500000)⟩, ⟨456, true, (12397/100000)⟩, ⟨78, false, (127963/200000)⟩, ⟨13, true, (112847/1000000)⟩, ⟨123, true, (311449/1000000)⟩, ⟨156, true, (334441/1000000)⟩, ⟨146, true, (326337/1000000)⟩, ⟨137, true, (314491/1000000)⟩, ⟨156, false, (163637/250000)⟩, ⟨235, true, (176803/500000)⟩, ⟨14, true, (288863/1000000)⟩, ⟨37, true, (289239/1000000)⟩, ⟨34, true, (89903/250000)⟩, ⟨467, true, (52423/500000)⟩, ⟨357, true, (66683/500000)⟩, ⟨167, true, (128491/1000000)⟩, ⟨356, true, (128947/1000000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨346, true, (125449/1000000)⟩, ⟨38, true, (243/2500)⟩, ⟨469, false, (8150874617/12600200000)⟩, ⟨137, false, (37538343958207/62750000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (307615355007/502000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (539861/1000000)⟩, ⟨245, true, (2759551149/15750250000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨27, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (11020658441/63001000000)⟩, ⟨24, true, (11020658441/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 17, 18, 19, 22, 23, 24, 33, 35, 40, 43, 44, 45, 46, 47, 48, 50, 51, 52, 53, 54, 55, 58, 59, 60, 61, 63, 64, 65, 66, 67, 69, 72, 73, 74, 75, 77, 78, 79, 80, 81, 84, 85, 86, 87, 88, 89, 91, 93, 96, 97, 99, 100, 101, 102] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 3,4, false⟩, [29, 35, 54, 57, 13, 47, 19], ⟨347, true, (79817/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [29, 1, 54, 59, 67, 11, 53], ⟨236, true, (120651/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [29, 21, 51, 0, 65, 6, 13], ⟨16, true, (131601/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [30, 22, 52, 1, 65, 15, 62], ⟨67, true, (30163/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [28, 11, 47, 23, 70, 69, 67], ⟨26, true, (25423/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [29, 12, 48, 24, 10, 55], ⟨126, true, (4331/25000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [30, 44, 14, 5, 72, 71, 69], ⟨27, true, (30599/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [31, 45, 15, 6, 51, 48], ⟨157, true, (117951/1000000)⟩⟩]
def state5 : List Endpoint := [⟨157, true, (117951/1000000)⟩, ⟨27, true, (30599/250000)⟩, ⟨126, true, (4331/25000)⟩, ⟨26, true, (25423/250000)⟩, ⟨67, true, (30163/250000)⟩, ⟨16, true, (131601/1000000)⟩, ⟨236, true, (120651/1000000)⟩, ⟨347, true, (79817/500000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [31, 14, 51, 25, 32, 49], ⟨146, false, (641443/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [31, 25, 51, 52, 55, 8], ⟨346, true, (66353/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [31, 44, 47, 24, 21, 7, 65], ⟨17, true, (126707/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [20, 27, 46, 3, 58, 57, 1], ⟨347, true, (206221/1000000)⟩⟩, ⟨.polynomial 35, [71, 1, 50], ⟨14, true, (312707/1000000)⟩⟩, ⟨.polynomial 36, [70, 9, 48], ⟨56, true, (76663/250000)⟩⟩, ⟨.polynomial 0, [38, 2, 52], ⟨137, false, (288637/500000)⟩⟩, ⟨.polynomial 2, [76, 68, 35, 1, 43], ⟨36, true, (107643/1000000)⟩⟩]
def state6 : List Endpoint := [⟨36, true, (107643/1000000)⟩, ⟨137, false, (288637/500000)⟩, ⟨56, true, (76663/250000)⟩, ⟨14, true, (312707/1000000)⟩, ⟨347, true, (206221/1000000)⟩, ⟨17, true, (126707/1000000)⟩, ⟨346, true, (66353/500000)⟩, ⟨146, false, (641443/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 4, [82, 34, 77, 68, 42], ⟨38, true, (97783/1000000)⟩⟩, ⟨.polynomial 6, [63, 59, 5, 60, 2], ⟨346, true, (145027/1000000)⟩⟩, ⟨.polynomial 11, [81, 64, 5, 23, 43], ⟨13, true, (11547/62500)⟩⟩, ⟨.polynomial 37, [0, 57, 6, 27, 43], ⟨17, true, (32951/250000)⟩⟩, ⟨.polynomial 15, [3, 59, 76, 65, 51], ⟨358, true, (97791/1000000)⟩⟩, ⟨.polynomial 16, [56, 4, 63, 77, 36, 74, 24], ⟨356, true, (67237/500000)⟩⟩, ⟨.polynomial 17, [65, 70, 64, 72, 30, 71, 49], ⟨167, true, (33373/250000)⟩⟩, ⟨.polynomial 38, [74, 66, 25, 28, 72, 67, 47], ⟨256, true, (136277/1000000)⟩⟩]
def state7 : List Endpoint := [⟨256, true, (136277/1000000)⟩, ⟨167, true, (33373/250000)⟩, ⟨356, true, (67237/500000)⟩, ⟨358, true, (97791/1000000)⟩, ⟨17, true, (32951/250000)⟩, ⟨13, true, (11547/62500)⟩, ⟨346, true, (145027/1000000)⟩, ⟨38, true, (97783/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨256, true, (136277/1000000)⟩, ⟨167, true, (33373/250000)⟩, ⟨356, true, (67237/500000)⟩, ⟨358, true, (97791/1000000)⟩, ⟨17, true, (32951/250000)⟩, ⟨13, true, (11547/62500)⟩, ⟨346, true, (145027/1000000)⟩, ⟨38, true, (97783/1000000)⟩, ⟨36, true, (107643/1000000)⟩, ⟨347, true, (206221/1000000)⟩, ⟨146, false, (641443/1000000)⟩, ⟨157, true, (117951/1000000)⟩, ⟨27, true, (30599/250000)⟩, ⟨126, true, (4331/25000)⟩, ⟨26, true, (25423/250000)⟩, ⟨67, true, (30163/250000)⟩, ⟨236, true, (120651/1000000)⟩, ⟨468, true, (65221/500000)⟩, ⟨456, true, (12397/100000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (539861/1000000)⟩, ⟨245, true, (2759551149/15750250000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (11020658441/63001000000)⟩, ⟨24, true, (11020658441/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 15, 16, 17, 18, 19, 20, 22, 25, 26, 47, 48, 49, 50, 51, 52, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 83, 84, 85, 87, 88, 89, 90] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 20, [2, 33, 30, 41, 37, 36, 10], ⟨357, true, (138023/1000000)⟩⟩, ⟨.polynomial 39, [59, 19, 55, 45, 57, 7, 23], ⟨46, true, (134717/1000000)⟩⟩, ⟨.polynomial 21, [44, 3, 38, 39, 43, 32, 21], ⟨467, true, (105551/1000000)⟩⟩, ⟨.polynomial 23, [31, 54, 2], ⟨37, false, (20171/31250)⟩⟩, ⟨.polynomial 24, [12, 19, 41], ⟨37, true, (64259/200000)⟩⟩, ⟨.polynomial 25, [57, 9, 38], ⟨14, true, (79451/250000)⟩⟩, ⟨.polynomial 26, [4, 54, 23], ⟨48, true, (358159/1000000)⟩⟩, ⟨.polynomial 27, [23, 51, 13], ⟨234, true, (179339/500000)⟩⟩]
def state8 : List Endpoint := [⟨234, true, (179339/500000)⟩, ⟨48, true, (358159/1000000)⟩, ⟨14, true, (79451/250000)⟩, ⟨37, true, (64259/200000)⟩, ⟨37, false, (20171/31250)⟩, ⟨467, true, (105551/1000000)⟩, ⟨46, true, (134717/1000000)⟩, ⟨357, true, (138023/1000000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 29, [27, 10, 46], ⟨156, false, (649021/1000000)⟩⟩, ⟨.polynomial 30, [47, 46, 10], ⟨137, true, (79873/250000)⟩⟩, ⟨.polynomial 31, [43, 7, 11], ⟨146, true, (332043/1000000)⟩⟩, ⟨.polynomial 32, [22, 41, 12], ⟨156, true, (344443/1000000)⟩⟩, ⟨.polynomial 33, [4], ⟨123, true, (179339/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [41, 12, 64, 8, 20, 37], ⟨78, false, (79387/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [42, 13, 65, 9, 7, 54, 48], ⟨478, true, (26951/200000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [11, 52, 30, 23, 68, 57, 50], ⟨456, true, (125501/1000000)⟩⟩]
def state9 : List Endpoint := [⟨456, true, (125501/1000000)⟩, ⟨478, true, (26951/200000)⟩, ⟨78, false, (79387/125000)⟩, ⟨123, true, (179339/500000)⟩, ⟨156, true, (344443/1000000)⟩, ⟨146, true, (332043/1000000)⟩, ⟨137, true, (79873/250000)⟩, ⟨156, false, (649021/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [12, 53, 31, 24, 9, 56, 1], ⟨468, true, (138167/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [44, 50, 21, 69, 31, 61, 30], ⟨267, true, (103983/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [44, 1, 66, 16, 76, 10, 65], ⟨236, true, (125813/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [42, 25, 63, 0, 31, 14, 71], ⟨67, true, (32907/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [40, 9, 58, 26, 7, 65], ⟨126, true, (4829/25000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [41, 54, 11, 30, 79, 78, 76], ⟨27, true, (122863/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [42, 55, 12, 31, 27, 16], ⟨17, true, (67723/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [43, 56, 13, 32, 62, 59], ⟨157, true, (23731/200000)⟩⟩]
def state10 : List Endpoint := [⟨157, true, (23731/200000)⟩, ⟨17, true, (67723/500000)⟩, ⟨27, true, (122863/1000000)⟩, ⟨126, true, (4829/25000)⟩, ⟨67, true, (32907/250000)⟩, ⟨236, true, (125813/1000000)⟩, ⟨267, true, (103983/1000000)⟩, ⟨468, true, (138167/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [43, 12, 62, 26, 44, 60], ⟨146, false, (158979/250000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [16, 26, 55, 1, 67, 66, 31], ⟨347, true, (52297/250000)⟩⟩, ⟨.polynomial 35, [78, 3, 59], ⟨14, true, (160723/500000)⟩⟩, ⟨.polynomial 36, [78, 7, 57], ⟨56, true, (79407/250000)⟩⟩, ⟨.polynomial 40, [9, 28, 30], ⟨235, true, (99141/250000)⟩⟩, ⟨.polynomial 41, [10, 11, 66], ⟨237, true, (80699/250000)⟩⟩, ⟨.polynomial 0, [50, 4, 63], ⟨137, false, (574307/1000000)⟩⟩, ⟨.polynomial 2, [85, 79, 38, 3, 55], ⟨36, true, (109071/1000000)⟩⟩]
def state11 : List Endpoint := [⟨36, true, (109071/1000000)⟩, ⟨137, false, (574307/1000000)⟩, ⟨237, true, (80699/250000)⟩, ⟨235, true, (99141/250000)⟩, ⟨56, true, (79407/250000)⟩, ⟨14, true, (160723/500000)⟩, ⟨347, true, (52297/250000)⟩, ⟨146, false, (158979/250000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨36, true, (109071/1000000)⟩, ⟨137, false, (574307/1000000)⟩, ⟨237, true, (80699/250000)⟩, ⟨235, true, (99141/250000)⟩, ⟨14, true, (160723/500000)⟩, ⟨347, true, (52297/250000)⟩, ⟨146, false, (158979/250000)⟩, ⟨157, true, (23731/200000)⟩, ⟨27, true, (122863/1000000)⟩, ⟨126, true, (4829/25000)⟩, ⟨67, true, (32907/250000)⟩, ⟨236, true, (125813/1000000)⟩, ⟨456, true, (125501/1000000)⟩, ⟨78, false, (79387/125000)⟩, ⟨123, true, (179339/500000)⟩, ⟨137, true, (79873/250000)⟩, ⟨357, true, (138023/1000000)⟩, ⟨358, true, (97791/1000000)⟩, ⟨26, true, (25423/250000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (539861/1000000)⟩, ⟨245, true, (2759551149/15750250000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (11020658441/63001000000)⟩, ⟨24, true, (11020658441/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 5, 6, 7, 8, 10, 11, 12, 13, 16, 18, 19, 22, 31, 35, 46, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.polynomial 4, [58, 17, 54, 47, 22], ⟨38, true, (1528/15625)⟩⟩, ⟨.polynomial 6, [42, 38, 6, 39, 2], ⟨346, true, (146257/1000000)⟩⟩, ⟨.polynomial 11, [57, 43, 6, 16, 23], ⟨13, true, (102589/500000)⟩⟩, ⟨.polynomial 37, [0, 36, 7, 18, 23], ⟨17, true, (138941/1000000)⟩⟩, ⟨.polynomial 15, [3, 38, 54, 44, 30], ⟨358, true, (1528/15625)⟩⟩, ⟨.polynomial 16, [35, 4, 42, 55, 21, 53, 18], ⟨356, true, (136157/1000000)⟩⟩, ⟨.polynomial 17, [44, 49, 43, 51, 21, 50, 29], ⟨167, true, (134197/1000000)⟩⟩, ⟨.polynomial 38, [53, 45, 19, 21, 51, 46, 27], ⟨256, true, (4487/31250)⟩⟩]
def state12 : List Endpoint := [⟨256, true, (4487/31250)⟩, ⟨167, true, (134197/1000000)⟩, ⟨356, true, (136157/1000000)⟩, ⟨358, true, (1528/15625)⟩, ⟨17, true, (138941/1000000)⟩, ⟨13, true, (102589/500000)⟩, ⟨346, true, (146257/1000000)⟩, ⟨38, true, (1528/15625)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 20, [2, 41, 38, 49, 45, 44, 14], ⟨357, true, (139469/1000000)⟩⟩, ⟨.polynomial 42, [67, 44, 12, 61, 65, 14, 37], ⟨247, true, (46847/500000)⟩⟩, ⟨.polynomial 43, [5, 20, 60, 47, 9, 40, 38], ⟨678, true, (49349/500000)⟩⟩, ⟨.polynomial 21, [53, 4, 47, 48, 52, 41, 30], ⟨467, true, (2113/20000)⟩⟩, ⟨.polynomial 23, [40, 63, 3], ⟨37, false, (322013/500000)⟩⟩, ⟨.polynomial 24, [13, 23, 50], ⟨37, true, (333699/1000000)⟩⟩, ⟨.polynomial 25, [66, 10, 47], ⟨14, true, (324941/1000000)⟩⟩, ⟨.polynomial 27, [26, 59, 13], ⟨234, true, (36507/100000)⟩⟩]
def state13 : List Endpoint := [⟨234, true, (36507/100000)⟩, ⟨14, true, (324941/1000000)⟩, ⟨37, true, (333699/1000000)⟩, ⟨37, false, (322013/500000)⟩, ⟨467, true, (2113/20000)⟩, ⟨678, true, (49349/500000)⟩, ⟨247, true, (46847/500000)⟩, ⟨357, true, (139469/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 29, [35, 10, 54], ⟨156, false, (323669/500000)⟩⟩, ⟨.polynomial 30, [55, 54, 10], ⟨137, true, (320197/1000000)⟩⟩, ⟨.polynomial 31, [51, 6, 11], ⟨146, true, (332847/1000000)⟩⟩, ⟨.polynomial 32, [26, 49, 12], ⟨156, true, (86463/250000)⟩⟩, ⟨.polynomial 33, [4], ⟨123, true, (36507/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [49, 12, 72, 7, 20, 45], ⟨78, false, (633649/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [9, 59, 32, 22, 75, 64, 57], ⟨456, true, (63047/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [50, 56, 19, 75, 41, 67, 32], ⟨267, true, (26611/250000)⟩⟩]
def state14 : List Endpoint := [⟨267, true, (26611/250000)⟩, ⟨456, true, (63047/500000)⟩, ⟨78, false, (633649/1000000)⟩, ⟨123, true, (36507/100000)⟩, ⟨156, true, (86463/250000)⟩, ⟨146, true, (332847/1000000)⟩, ⟨137, true, (320197/1000000)⟩, ⟨156, false, (323669/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [2, 13, 72, 34, 82, 26, 71], ⟨236, true, (63363/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [48, 23, 69, 0, 33, 11, 77], ⟨67, true, (26707/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [46, 7, 64, 24, 5, 71], ⟨126, true, (48979/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [47, 60, 9, 32, 85, 84, 82], ⟨27, true, (122929/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [48, 61, 10, 33, 25, 13], ⟨17, true, (35119/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [49, 62, 11, 34, 68, 65], ⟨157, true, (23751/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [49, 10, 68, 24, 50, 66], ⟨146, false, (634233/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [14, 24, 61, 1, 73, 72, 29], ⟨347, true, (209639/1000000)⟩⟩]
def state15 : List Endpoint := [⟨347, true, (209639/1000000)⟩, ⟨146, false, (634233/1000000)⟩, ⟨157, true, (23751/200000)⟩, ⟨17, true, (35119/250000)⟩, ⟨27, true, (122929/1000000)⟩, ⟨126, true, (48979/250000)⟩, ⟨67, true, (26707/200000)⟩, ⟨236, true, (63363/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def kept16 : List Endpoint := [⟨347, true, (209639/1000000)⟩, ⟨146, false, (634233/1000000)⟩, ⟨157, true, (23751/200000)⟩, ⟨17, true, (35119/250000)⟩, ⟨27, true, (122929/1000000)⟩, ⟨126, true, (48979/250000)⟩, ⟨67, true, (26707/200000)⟩, ⟨236, true, (63363/500000)⟩, ⟨267, true, (26611/250000)⟩, ⟨456, true, (63047/500000)⟩, ⟨78, false, (633649/1000000)⟩, ⟨123, true, (36507/100000)⟩, ⟨137, true, (320197/1000000)⟩, ⟨247, true, (46847/500000)⟩, ⟨357, true, (139469/1000000)⟩, ⟨256, true, (4487/31250)⟩, ⟨356, true, (136157/1000000)⟩, ⟨358, true, (1528/15625)⟩, ⟨38, true, (1528/15625)⟩, ⟨26, true, (25423/250000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (539861/1000000)⟩, ⟨245, true, (2759551149/15750250000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (11020658441/63001000000)⟩, ⟨24, true, (11020658441/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked16 : references state15 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 22, 23, 24, 26, 27, 31, 50, 51, 52, 53, 55, 56, 57, 59, 60, 61, 62, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90] = some kept16 := by decide +kernel

def steps16 : List Step := [⟨.polynomial 35, [49, 3, 32], ⟨14, true, (81619/250000)⟩⟩, ⟨.polynomial 36, [49, 7, 30], ⟨56, true, (63907/200000)⟩⟩, ⟨.polynomial 40, [9, 17, 18], ⟨235, true, (406467/1000000)⟩⟩, ⟨.polynomial 41, [10, 11, 38], ⟨237, true, (32617/100000)⟩⟩, ⟨.polynomial 0, [25, 4, 36], ⟨137, false, (17933/31250)⟩⟩, ⟨.polynomial 2, [56, 50, 23, 3, 29], ⟨36, true, (109287/1000000)⟩⟩, ⟨.polynomial 6, [45, 41, 6, 42, 1], ⟨346, true, (29289/200000)⟩⟩, ⟨.polynomial 11, [59, 46, 6, 18, 29], ⟨13, true, (209617/1000000)⟩⟩]
def state16 : List Endpoint := [⟨13, true, (209617/1000000)⟩, ⟨346, true, (29289/200000)⟩, ⟨36, true, (109287/1000000)⟩, ⟨137, false, (17933/31250)⟩, ⟨237, true, (32617/100000)⟩, ⟨235, true, (406467/1000000)⟩, ⟨56, true, (63907/200000)⟩, ⟨14, true, (81619/250000)⟩] ++ kept16
theorem checked16 : replayWithCorners facts clauses kept16 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 37, [0, 40, 7, 20, 29], ⟨17, true, (35377/250000)⟩⟩, ⟨.polynomial 16, [38, 27, 44, 56, 23, 54, 19], ⟨356, true, (3417/25000)⟩⟩, ⟨.polynomial 17, [46, 23, 45, 52, 22, 51, 33], ⟨167, true, (67197/500000)⟩⟩, ⟨.polynomial 38, [54, 47, 20, 22, 52, 48, 32], ⟨256, true, (72373/500000)⟩⟩, ⟨.polynomial 20, [2, 44, 41, 51, 47, 46, 13], ⟨357, true, (27983/200000)⟩⟩, ⟨.polynomial 42, [68, 46, 10, 62, 66, 13, 40], ⟨247, true, (47417/500000)⟩⟩, ⟨.polynomial 43, [31, 20, 61, 49, 32, 43, 41], ⟨678, true, (98911/1000000)⟩⟩, ⟨.polynomial 21, [55, 4, 49, 50, 54, 44, 35], ⟨467, true, (52839/500000)⟩⟩]
def state17 : List Endpoint := [⟨467, true, (52839/500000)⟩, ⟨678, true, (98911/1000000)⟩, ⟨247, true, (47417/500000)⟩, ⟨357, true, (27983/200000)⟩, ⟨256, true, (72373/500000)⟩, ⟨167, true, (67197/500000)⟩, ⟨356, true, (3417/25000)⟩, ⟨17, true, (35377/250000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 23, [43, 64, 3], ⟨37, false, (32179/50000)⟩⟩, ⟨.polynomial 24, [11, 23, 52], ⟨37, true, (167911/500000)⟩⟩, ⟨.polynomial 25, [67, 9, 50], ⟨14, true, (81877/250000)⟩⟩, ⟨.polynomial 27, [26, 60, 12], ⟨234, true, (366171/1000000)⟩⟩, ⟨.polynomial 29, [40, 10, 56], ⟨156, false, (129363/200000)⟩⟩, ⟨.polynomial 30, [57, 56, 10], ⟨137, true, (160197/500000)⟩⟩, ⟨.polynomial 31, [54, 6, 11], ⟨146, true, (20817/62500)⟩⟩, ⟨.polynomial 32, [25, 52, 12], ⟨156, true, (346149/1000000)⟩⟩]
def state18 : List Endpoint := [⟨156, true, (346149/1000000)⟩, ⟨146, true, (20817/62500)⟩, ⟨137, true, (160197/500000)⟩, ⟨156, false, (129363/200000)⟩, ⟨234, true, (366171/1000000)⟩, ⟨14, true, (81877/250000)⟩, ⟨37, true, (167911/500000)⟩, ⟨37, false, (32179/50000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 33, [4], ⟨123, true, (366171/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [52, 12, 73, 7, 43, 49], ⟨78, false, (633203/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [9, 61, 32, 20, 76, 66, 59], ⟨456, true, (126207/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [53, 59, 18, 76, 46, 68, 32], ⟨267, true, (3337/31250)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [2, 13, 73, 34, 83, 24, 72], ⟨236, true, (63623/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [52, 22, 70, 0, 33, 11, 78], ⟨67, true, (133857/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [51, 7, 66, 23, 5, 72], ⟨126, true, (49107/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [52, 63, 9, 31, 86, 85, 83], ⟨27, true, (30737/250000)⟩⟩]
def state19 : List Endpoint := [⟨27, true, (30737/250000)⟩, ⟨126, true, (49107/250000)⟩, ⟨67, true, (133857/1000000)⟩, ⟨236, true, (63623/500000)⟩, ⟨267, true, (3337/31250)⟩, ⟨456, true, (126207/1000000)⟩, ⟨78, false, (633203/1000000)⟩, ⟨123, true, (366171/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [53, 64, 10, 32, 24, 13], ⟨17, true, (70979/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [54, 65, 11, 33, 70, 67], ⟨157, true, (59391/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [54, 10, 70, 24, 55, 68], ⟨146, false, (63371/100000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [14, 24, 64, 1, 75, 74, 28], ⟨347, true, (13109/62500)⟩⟩, ⟨.polynomial 35, [85, 3, 68], ⟨14, true, (163979/500000)⟩⟩, ⟨.polynomial 36, [85, 7, 66], ⟨56, true, (319857/1000000)⟩⟩, ⟨.polynomial 40, [9, 26, 28], ⟨235, true, (12771/31250)⟩⟩, ⟨.polynomial 41, [10, 11, 74], ⟨237, true, (32703/100000)⟩⟩]
def state20 : List Endpoint := [⟨237, true, (32703/100000)⟩, ⟨235, true, (12771/31250)⟩, ⟨56, true, (319857/1000000)⟩, ⟨14, true, (163979/500000)⟩, ⟨347, true, (13109/62500)⟩, ⟨146, false, (63371/100000)⟩, ⟨157, true, (59391/500000)⟩, ⟨17, true, (70979/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨237, true, (32703/100000)⟩, ⟨235, true, (12771/31250)⟩, ⟨56, true, (319857/1000000)⟩, ⟨14, true, (163979/500000)⟩, ⟨347, true, (13109/62500)⟩, ⟨146, false, (63371/100000)⟩, ⟨157, true, (59391/500000)⟩, ⟨27, true, (30737/250000)⟩, ⟨126, true, (49107/250000)⟩, ⟨67, true, (133857/1000000)⟩, ⟨236, true, (63623/500000)⟩, ⟨456, true, (126207/1000000)⟩, ⟨78, false, (633203/1000000)⟩, ⟨123, true, (366171/1000000)⟩, ⟨137, true, (160197/500000)⟩, ⟨247, true, (47417/500000)⟩, ⟨357, true, (27983/200000)⟩, ⟨358, true, (1528/15625)⟩, ⟨38, true, (1528/15625)⟩, ⟨26, true, (25423/250000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (539861/1000000)⟩, ⟨245, true, (2759551149/15750250000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (11020658441/63001000000)⟩, ⟨24, true, (11020658441/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 18, 26, 27, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 0, [21, 4, 32], ⟨137, false, (573751/1000000)⟩⟩, ⟨.polynomial 2, [52, 46, 19, 3, 25], ⟨36, true, (109323/1000000)⟩⟩, ⟨.polynomial 6, [41, 37, 6, 38, 1], ⟨346, true, (18311/125000)⟩⟩, ⟨.polynomial 11, [55, 42, 6, 16, 25], ⟨13, true, (105323/500000)⟩⟩, ⟨.polynomial 37, [0, 36, 7, 18, 25], ⟨17, true, (17779/125000)⟩⟩, ⟨.polynomial 16, [34, 23, 40, 52, 21, 50, 17], ⟨356, true, (136841/1000000)⟩⟩, ⟨.polynomial 17, [42, 21, 41, 48, 20, 47, 29], ⟨167, true, (67291/500000)⟩⟩, ⟨.polynomial 38, [50, 43, 18, 20, 48, 44, 28], ⟨256, true, (18119/125000)⟩⟩]
def state21 : List Endpoint := [⟨256, true, (18119/125000)⟩, ⟨167, true, (67291/500000)⟩, ⟨356, true, (136841/1000000)⟩, ⟨17, true, (17779/125000)⟩, ⟨13, true, (105323/500000)⟩, ⟨346, true, (18311/125000)⟩, ⟨36, true, (109323/1000000)⟩, ⟨137, false, (573751/1000000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 20, [2, 40, 37, 47, 43, 42, 13], ⟨357, true, (28011/200000)⟩⟩, ⟨.polynomial 42, [64, 42, 10, 58, 62, 13, 36], ⟨247, true, (95089/1000000)⟩⟩, ⟨.polynomial 43, [27, 19, 57, 45, 28, 39, 37], ⟨678, true, (98947/1000000)⟩⟩, ⟨.polynomial 21, [51, 4, 45, 46, 50, 40, 31], ⟨467, true, (13213/125000)⟩⟩, ⟨.polynomial 23, [39, 60, 3], ⟨37, false, (8043/12500)⟩⟩, ⟨.polynomial 24, [11, 22, 48], ⟨37, true, (16809/50000)⟩⟩, ⟨.polynomial 25, [63, 9, 46], ⟨14, true, (41029/125000)⟩⟩, ⟨.polynomial 27, [25, 56, 12], ⟨234, true, (183367/500000)⟩⟩]
def state22 : List Endpoint := [⟨234, true, (183367/500000)⟩, ⟨14, true, (41029/125000)⟩, ⟨37, true, (16809/50000)⟩, ⟨37, false, (8043/12500)⟩, ⟨467, true, (13213/125000)⟩, ⟨678, true, (98947/1000000)⟩, ⟨247, true, (95089/1000000)⟩, ⟨357, true, (28011/200000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 29, [36, 10, 52], ⟨156, false, (323327/500000)⟩⟩, ⟨.polynomial 30, [53, 52, 10], ⟨137, true, (160291/500000)⟩⟩, ⟨.polynomial 31, [50, 6, 11], ⟨146, true, (166643/500000)⟩⟩, ⟨.polynomial 32, [25, 48, 12], ⟨156, true, (86591/250000)⟩⟩, ⟨.polynomial 33, [4], ⟨123, true, (183367/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [48, 12, 69, 7, 39, 45], ⟨78, false, (633063/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [9, 57, 31, 20, 72, 62, 55], ⟨456, true, (126229/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [49, 55, 18, 72, 42, 64, 31], ⟨267, true, (106847/1000000)⟩⟩]
def state23 : List Endpoint := [⟨267, true, (106847/1000000)⟩, ⟨456, true, (126229/1000000)⟩, ⟨78, false, (633063/1000000)⟩, ⟨123, true, (183367/500000)⟩, ⟨156, true, (86591/250000)⟩, ⟨146, true, (166643/500000)⟩, ⟨137, true, (160291/500000)⟩, ⟨156, false, (323327/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [2, 13, 69, 33, 79, 24, 68], ⟨236, true, (6369/50000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [48, 22, 66, 0, 32, 11, 74], ⟨67, true, (133913/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [47, 7, 62, 23, 5, 68], ⟨126, true, (196731/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [48, 59, 9, 31, 82, 81, 79], ⟨27, true, (24593/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [49, 60, 10, 32, 24, 13], ⟨17, true, (71201/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [50, 61, 11, 33, 66, 63], ⟨157, true, (118809/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [50, 10, 66, 24, 51, 64], ⟨146, false, (633549/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [14, 24, 60, 1, 71, 70, 28], ⟨347, true, (8391/40000)⟩⟩]
def state24 : List Endpoint := [⟨347, true, (8391/40000)⟩, ⟨146, false, (633549/1000000)⟩, ⟨157, true, (118809/1000000)⟩, ⟨17, true, (71201/500000)⟩, ⟨27, true, (24593/200000)⟩, ⟨126, true, (196731/1000000)⟩, ⟨67, true, (133913/1000000)⟩, ⟨236, true, (6369/50000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨347, true, (8391/40000)⟩, ⟨146, false, (633549/1000000)⟩, ⟨157, true, (118809/1000000)⟩, ⟨17, true, (71201/500000)⟩, ⟨27, true, (24593/200000)⟩, ⟨126, true, (196731/1000000)⟩, ⟨67, true, (133913/1000000)⟩, ⟨236, true, (6369/50000)⟩, ⟨267, true, (106847/1000000)⟩, ⟨456, true, (126229/1000000)⟩, ⟨78, false, (633063/1000000)⟩, ⟨123, true, (183367/500000)⟩, ⟨137, true, (160291/500000)⟩, ⟨247, true, (95089/1000000)⟩, ⟨357, true, (28011/200000)⟩, ⟨256, true, (18119/125000)⟩, ⟨356, true, (136841/1000000)⟩, ⟨358, true, (1528/15625)⟩, ⟨38, true, (1528/15625)⟩, ⟨26, true, (25423/250000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (539861/1000000)⟩, ⟨245, true, (2759551149/15750250000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (11020658441/63001000000)⟩, ⟨24, true, (11020658441/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 22, 23, 24, 26, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.polynomial 35, [49, 3, 32], ⟨14, true, (164201/500000)⟩⟩, ⟨.polynomial 36, [49, 7, 30], ⟨56, true, (319913/1000000)⟩⟩, ⟨.polynomial 40, [9, 17, 18], ⟨235, true, (409173/1000000)⟩⟩, ⟨.polynomial 41, [10, 11, 38], ⟨237, true, (327227/1000000)⟩⟩, ⟨.polynomial 0, [25, 4, 36], ⟨137, false, (14343/25000)⟩⟩, ⟨.polynomial 2, [56, 50, 23, 3, 29], ⟨36, true, (109329/1000000)⟩⟩, ⟨.polynomial 6, [45, 41, 6, 42, 1], ⟨346, true, (146501/1000000)⟩⟩, ⟨.polynomial 11, [59, 46, 6, 18, 29], ⟨13, true, (211043/1000000)⟩⟩]
def state25 : List Endpoint := [⟨13, true, (211043/1000000)⟩, ⟨346, true, (146501/1000000)⟩, ⟨36, true, (109329/1000000)⟩, ⟨137, false, (14343/25000)⟩, ⟨237, true, (327227/1000000)⟩, ⟨235, true, (409173/1000000)⟩, ⟨56, true, (319913/1000000)⟩, ⟨14, true, (164201/500000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 37, [0, 40, 7, 20, 29], ⟨17, true, (142507/1000000)⟩⟩, ⟨.polynomial 16, [38, 27, 44, 56, 23, 54, 19], ⟨356, true, (34223/250000)⟩⟩, ⟨.polynomial 17, [46, 23, 45, 52, 22, 51, 33], ⟨167, true, (26929/200000)⟩⟩, ⟨.polynomial 38, [54, 47, 20, 22, 52, 48, 32], ⟨256, true, (72521/500000)⟩⟩, ⟨.polynomial 20, [2, 44, 41, 51, 47, 46, 13], ⟨357, true, (70049/500000)⟩⟩, ⟨.polynomial 42, [68, 46, 10, 62, 66, 13, 40], ⟨247, true, (95149/1000000)⟩⟩, ⟨.polynomial 43, [31, 20, 61, 49, 32, 43, 41], ⟨678, true, (98953/1000000)⟩⟩, ⟨.polynomial 21, [55, 4, 49, 50, 54, 44, 35], ⟨467, true, (105713/1000000)⟩⟩]
def state26 : List Endpoint := [⟨467, true, (105713/1000000)⟩, ⟨678, true, (98953/1000000)⟩, ⟨247, true, (95149/1000000)⟩, ⟨357, true, (70049/500000)⟩, ⟨256, true, (72521/500000)⟩, ⟨167, true, (26929/200000)⟩, ⟨356, true, (34223/250000)⟩, ⟨17, true, (142507/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 23, [43, 64, 3], ⟨37, false, (643397/1000000)⟩⟩, ⟨.polynomial 24, [11, 23, 52], ⟨37, true, (168121/500000)⟩⟩, ⟨.polynomial 25, [67, 9, 50], ⟨14, true, (328507/1000000)⟩⟩, ⟨.polynomial 27, [26, 60, 12], ⟨234, true, (366881/1000000)⟩⟩, ⟨.polynomial 29, [40, 10, 56], ⟨156, false, (646603/1000000)⟩⟩, ⟨.polynomial 30, [57, 56, 10], ⟨137, true, (64129/200000)⟩⟩, ⟨.polynomial 31, [54, 6, 11], ⟨146, true, (166679/500000)⟩⟩, ⟨.polynomial 32, [25, 52, 12], ⟨156, true, (173227/500000)⟩⟩]
def state27 : List Endpoint := [⟨156, true, (173227/500000)⟩, ⟨146, true, (166679/500000)⟩, ⟨137, true, (64129/200000)⟩, ⟨156, false, (646603/1000000)⟩, ⟨234, true, (366881/1000000)⟩, ⟨14, true, (328507/1000000)⟩, ⟨37, true, (168121/500000)⟩, ⟨37, false, (643397/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 33, [4], ⟨123, true, (366881/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [52, 12, 73, 7, 43, 49], ⟨78, false, (31651/50000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [9, 61, 32, 20, 76, 66, 59], ⟨456, true, (63117/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [53, 59, 18, 76, 46, 68, 32], ⟨267, true, (21377/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [2, 13, 73, 34, 83, 24, 72], ⟨236, true, (127411/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [52, 22, 70, 0, 33, 11, 78], ⟨67, true, (133927/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [51, 7, 66, 23, 5, 72], ⟨126, true, (196817/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [52, 63, 9, 31, 86, 85, 83], ⟨27, true, (122971/1000000)⟩⟩]
def state28 : List Endpoint := [⟨27, true, (122971/1000000)⟩, ⟨126, true, (196817/1000000)⟩, ⟨67, true, (133927/1000000)⟩, ⟨236, true, (127411/1000000)⟩, ⟨267, true, (21377/200000)⟩, ⟨456, true, (63117/500000)⟩, ⟨78, false, (31651/50000)⟩, ⟨123, true, (366881/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [53, 64, 10, 32, 24, 13], ⟨17, true, (142569/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [54, 65, 11, 33, 70, 67], ⟨157, true, (59409/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [54, 10, 70, 24, 55, 68], ⟨146, false, (316749/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [14, 24, 64, 1, 75, 74, 28], ⟨347, true, (26223/125000)⟩⟩, ⟨.polynomial 35, [85, 3, 68], ⟨14, true, (328569/1000000)⟩⟩, ⟨.polynomial 36, [85, 7, 66], ⟨56, true, (319927/1000000)⟩⟩, ⟨.polynomial 40, [9, 26, 28], ⟨235, true, (81869/200000)⟩⟩, ⟨.polynomial 41, [10, 11, 74], ⟨237, true, (5114/15625)⟩⟩]
def state29 : List Endpoint := [⟨237, true, (5114/15625)⟩, ⟨235, true, (81869/200000)⟩, ⟨56, true, (319927/1000000)⟩, ⟨14, true, (328569/1000000)⟩, ⟨347, true, (26223/125000)⟩, ⟨146, false, (316749/500000)⟩, ⟨157, true, (59409/500000)⟩, ⟨17, true, (142569/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨237, true, (5114/15625)⟩, ⟨235, true, (81869/200000)⟩, ⟨56, true, (319927/1000000)⟩, ⟨14, true, (328569/1000000)⟩, ⟨347, true, (26223/125000)⟩, ⟨146, false, (316749/500000)⟩, ⟨157, true, (59409/500000)⟩, ⟨27, true, (122971/1000000)⟩, ⟨126, true, (196817/1000000)⟩, ⟨67, true, (133927/1000000)⟩, ⟨236, true, (127411/1000000)⟩, ⟨456, true, (63117/500000)⟩, ⟨78, false, (31651/50000)⟩, ⟨123, true, (366881/1000000)⟩, ⟨137, true, (64129/200000)⟩, ⟨247, true, (95149/1000000)⟩, ⟨357, true, (70049/500000)⟩, ⟨358, true, (1528/15625)⟩, ⟨38, true, (1528/15625)⟩, ⟨26, true, (25423/250000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (539861/1000000)⟩, ⟨245, true, (2759551149/15750250000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (11020658441/63001000000)⟩, ⟨24, true, (11020658441/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 18, 26, 27, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 0, [21, 4, 32], ⟨137, false, (573711/1000000)⟩⟩, ⟨.polynomial 2, [51, 46, 19, 3, 25], ⟨36, true, (109331/1000000)⟩⟩, ⟨.polynomial 6, [41, 37, 6, 38, 1], ⟨346, true, (29301/200000)⟩⟩, ⟨.polynomial 11, [54, 42, 6, 16, 25], ⟨13, true, (6599/31250)⟩⟩, ⟨.polynomial 37, [0, 36, 7, 18, 25], ⟨17, true, (28521/200000)⟩⟩, ⟨.polynomial 16, [34, 23, 40, 52, 21, 50, 17], ⟨356, true, (34227/250000)⟩⟩, ⟨.polynomial 17, [42, 21, 41, 48, 20, 47, 29], ⟨167, true, (67331/500000)⟩⟩, ⟨.polynomial 38, [50, 43, 18, 20, 48, 44, 28], ⟨256, true, (29013/200000)⟩⟩]
def state30 : List Endpoint := [⟨256, true, (29013/200000)⟩, ⟨167, true, (67331/500000)⟩, ⟨356, true, (34227/250000)⟩, ⟨17, true, (28521/200000)⟩, ⟨13, true, (6599/31250)⟩, ⟨346, true, (29301/200000)⟩, ⟨36, true, (109331/1000000)⟩, ⟨137, false, (573711/1000000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 20, [2, 40, 37, 47, 43, 42, 13], ⟨357, true, (140111/1000000)⟩⟩, ⟨.polynomial 42, [63, 42, 10, 58, 61, 13, 36], ⟨247, true, (95169/1000000)⟩⟩, ⟨.polynomial 43, [27, 19, 57, 45, 28, 39, 37], ⟨678, true, (19791/200000)⟩⟩, ⟨.polynomial 21, [51, 4, 45, 46, 50, 40, 31], ⟨467, true, (26429/250000)⟩⟩, ⟨.polynomial 24, [10, 21, 47], ⟨37, true, (168129/500000)⟩⟩, ⟨.polynomial 25, [62, 8, 45], ⟨14, true, (65721/200000)⟩⟩, ⟨.polynomial 27, [24, 55, 11], ⟨234, true, (91729/250000)⟩⟩, ⟨.polynomial 29, [35, 9, 51], ⟨156, false, (646587/1000000)⟩⟩]
def state31 : List Endpoint := [⟨156, false, (646587/1000000)⟩, ⟨234, true, (91729/250000)⟩, ⟨14, true, (65721/200000)⟩, ⟨37, true, (168129/500000)⟩, ⟨467, true, (26429/250000)⟩, ⟨678, true, (19791/200000)⟩, ⟨247, true, (95169/1000000)⟩, ⟨357, true, (140111/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 30, [52, 51, 9], ⟨137, true, (160331/500000)⟩⟩, ⟨.polynomial 31, [49, 5, 10], ⟨146, true, (166689/500000)⟩⟩, ⟨.polynomial 32, [24, 47, 11], ⟨156, true, (4331/12500)⟩⟩, ⟨.polynomial 33, [4], ⟨123, true, (91729/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [47, 11, 68, 7, 38, 44], ⟨78, false, (633007/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [47, 53, 16, 70, 40, 62, 29], ⟨267, true, (21379/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [1, 11, 67, 31, 76, 22, 66], ⟨236, true, (63711/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [46, 20, 64, 0, 30, 10, 72], ⟨67, true, (13393/100000)⟩⟩]
def state32 : List Endpoint := [⟨67, true, (13393/100000)⟩, ⟨236, true, (63711/500000)⟩, ⟨267, true, (21379/200000)⟩, ⟨78, false, (633007/1000000)⟩, ⟨123, true, (91729/250000)⟩, ⟨156, true, (4331/12500)⟩, ⟨146, true, (166689/500000)⟩, ⟨137, true, (160331/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [45, 6, 60, 21, 4, 66], ⟨126, true, (196839/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [46, 57, 8, 29, 79, 78, 76], ⟨27, true, (122973/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [47, 58, 9, 30, 22, 12], ⟨17, true, (4457/31250)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [48, 59, 10, 31, 64, 61], ⟨157, true, (5941/50000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [48, 9, 64, 22, 49, 62], ⟨146, false, (316741/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [13, 22, 58, 1, 69, 68, 26], ⟨347, true, (209787/1000000)⟩⟩, ⟨.polynomial 44, [28, 6, 65], ⟨37, true, (336261/1000000)⟩⟩, ⟨.polynomial 35, [80, 4, 63], ⟨14, true, (20539/62500)⟩⟩]
def state33 : List Endpoint := [⟨14, true, (20539/62500)⟩, ⟨37, true, (336261/1000000)⟩, ⟨347, true, (209787/1000000)⟩, ⟨146, false, (316741/500000)⟩, ⟨157, true, (5941/50000)⟩, ⟨17, true, (4457/31250)⟩, ⟨27, true, (122973/1000000)⟩, ⟨126, true, (196839/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨14, true, (20539/62500)⟩, ⟨37, true, (336261/1000000)⟩, ⟨347, true, (209787/1000000)⟩, ⟨146, false, (316741/500000)⟩, ⟨157, true, (5941/50000)⟩, ⟨27, true, (122973/1000000)⟩, ⟨126, true, (196839/1000000)⟩, ⟨67, true, (13393/100000)⟩, ⟨236, true, (63711/500000)⟩, ⟨267, true, (21379/200000)⟩, ⟨78, false, (633007/1000000)⟩, ⟨123, true, (91729/250000)⟩, ⟨137, true, (160331/500000)⟩, ⟨678, true, (19791/200000)⟩, ⟨247, true, (95169/1000000)⟩, ⟨357, true, (140111/1000000)⟩, ⟨256, true, (29013/200000)⟩, ⟨356, true, (34227/250000)⟩, ⟨36, true, (109331/1000000)⟩, ⟨38, true, (1528/15625)⟩, ⟨26, true, (25423/250000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (539861/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (11020658441/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 15, 21, 22, 23, 24, 26, 30, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 83, 84, 86] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 40, [8, 16, 17], ⟨235, true, (81879/200000)⟩⟩, ⟨.polynomial 41, [9, 10, 37], ⟨237, true, (327317/1000000)⟩⟩, ⟨.polynomial 0, [24, 4, 35], ⟨137, false, (143427/250000)⟩⟩, ⟨.polynomial 6, [43, 39, 5, 40, 0], ⟨346, true, (73253/500000)⟩⟩, ⟨.polynomial 11, [54, 44, 4, 15, 27], ⟨13, true, (52801/250000)⟩⟩, ⟨.polynomial 37, [0, 38, 5, 17, 27], ⟨17, true, (28527/200000)⟩⟩, ⟨.polynomial 12, [1, 37, 52, 44, 32], ⟨139, true, (127553/1000000)⟩⟩, ⟨.polynomial 16, [37, 26, 43, 54, 22, 52, 17], ⟨356, true, (136913/1000000)⟩⟩]
def state34 : List Endpoint := [⟨356, true, (136913/1000000)⟩, ⟨139, true, (127553/1000000)⟩, ⟨17, true, (28527/200000)⟩, ⟨13, true, (52801/250000)⟩, ⟨346, true, (73253/500000)⟩, ⟨137, false, (143427/250000)⟩, ⟨237, true, (327317/1000000)⟩, ⟨235, true, (81879/200000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 17, [45, 22, 44, 51, 20, 50, 32], ⟨167, true, (134667/1000000)⟩⟩, ⟨.polynomial 20, [1, 42, 39, 49, 45, 44, 12], ⟨357, true, (35029/250000)⟩⟩, ⟨.polynomial 42, [62, 44, 9, 59, 61, 12, 38], ⟨247, true, (3807/40000)⟩⟩, ⟨.polynomial 25, [60, 5, 44], ⟨14, true, (65727/200000)⟩⟩, ⟨.polynomial 27, [20, 54, 8], ⟨234, true, (22933/62500)⟩⟩, ⟨.polynomial 29, [34, 5, 50], ⟨156, false, (323291/500000)⟩⟩, ⟨.polynomial 30, [51, 50, 5], ⟨137, true, (320667/1000000)⟩⟩, ⟨.polynomial 32, [19, 45, 6], ⟨156, true, (346487/1000000)⟩⟩]
def state35 : List Endpoint := [⟨156, true, (346487/1000000)⟩, ⟨137, true, (320667/1000000)⟩, ⟨156, false, (323291/500000)⟩, ⟨234, true, (22933/62500)⟩, ⟨14, true, (65727/200000)⟩, ⟨247, true, (3807/40000)⟩, ⟨357, true, (35029/250000)⟩, ⟨167, true, (134667/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 33, [3], ⟨123, true, (22933/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [45, 7, 65, 18, 36, 42], ⟨78, false, (316501/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [46, 8, 66, 19, 64, 11, 49], ⟨179, true, (48333/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [46, 52, 13, 68, 39, 61, 25], ⟨267, true, (53449/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [2, 33, 65, 27, 72, 18, 64], ⟨236, true, (5097/40000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [45, 17, 63, 0, 26, 22, 70], ⟨67, true, (133931/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [44, 55, 7, 24, 17, 10], ⟨17, true, (142641/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [45, 56, 8, 25, 61, 58], ⟨157, true, (118821/1000000)⟩⟩]
def state36 : List Endpoint := [⟨157, true, (118821/1000000)⟩, ⟨17, true, (142641/1000000)⟩, ⟨67, true, (133931/1000000)⟩, ⟨236, true, (5097/40000)⟩, ⟨267, true, (53449/500000)⟩, ⟨179, true, (48333/500000)⟩, ⟨78, false, (316501/500000)⟩, ⟨123, true, (22933/62500)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨157, true, (118821/1000000)⟩, ⟨17, true, (142641/1000000)⟩, ⟨67, true, (133931/1000000)⟩, ⟨236, true, (5097/40000)⟩, ⟨267, true, (53449/500000)⟩, ⟨179, true, (48333/500000)⟩, ⟨78, false, (316501/500000)⟩, ⟨123, true, (22933/62500)⟩, ⟨156, true, (346487/1000000)⟩, ⟨137, true, (320667/1000000)⟩, ⟨156, false, (323291/500000)⟩, ⟨247, true, (3807/40000)⟩, ⟨357, true, (35029/250000)⟩, ⟨167, true, (134667/1000000)⟩, ⟨356, true, (136913/1000000)⟩, ⟨346, true, (73253/500000)⟩, ⟨678, true, (19791/200000)⟩, ⟨36, true, (109331/1000000)⟩, ⟨38, true, (1528/15625)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (539861/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 20, 37, 42, 43, 45, 46, 47, 48, 49, 52, 53, 54, 55, 56, 57, 59, 60, 61, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 76] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [19, 8, 32, 14, 20, 30], ⟨146, false, (633477/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [11, 14, 27, 1, 36, 35, 16], ⟨347, true, (52447/250000)⟩⟩, ⟨.polynomial 44, [19, 4, 33], ⟨37, true, (168131/500000)⟩⟩, ⟨.polynomial 35, [45, 4, 32], ⟨14, true, (328641/1000000)⟩⟩, ⟨.polynomial 41, [7, 8, 35], ⟨237, true, (327323/1000000)⟩⟩, ⟨.polynomial 0, [25, 3, 34], ⟨137, false, (573707/1000000)⟩⟩, ⟨.polynomial 6, [40, 37, 4, 38, 0], ⟨346, true, (146507/1000000)⟩⟩, ⟨.polynomial 11, [50, 41, 3, 14, 28], ⟨13, true, (13201/62500)⟩⟩]
def state37 : List Endpoint := [⟨13, true, (13201/62500)⟩, ⟨346, true, (146507/1000000)⟩, ⟨137, false, (573707/1000000)⟩, ⟨237, true, (327323/1000000)⟩, ⟨14, true, (328641/1000000)⟩, ⟨37, true, (168131/500000)⟩, ⟨347, true, (52447/250000)⟩, ⟨146, false, (633477/1000000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 37, [0, 37, 4, 17, 28], ⟨17, true, (35661/250000)⟩⟩, ⟨.polynomial 16, [35, 27, 40, 49, 21, 48, 15], ⟨356, true, (68457/500000)⟩⟩, ⟨.polynomial 17, [42, 21, 41, 47, 19, 46, 32], ⟨167, true, (134669/1000000)⟩⟩, ⟨.polynomial 20, [1, 40, 37, 45, 42, 41, 10], ⟨357, true, (140117/1000000)⟩⟩, ⟨.polynomial 21, [47, 1, 42, 43, 46, 38, 31], ⟨467, true, (105717/1000000)⟩⟩, ⟨.polynomial 25, [55, 4, 42], ⟨14, true, (82161/250000)⟩⟩, ⟨.polynomial 27, [17, 50, 7], ⟨234, true, (91733/250000)⟩⟩, ⟨.polynomial 30, [47, 46, 4], ⟨137, true, (320669/1000000)⟩⟩]
def state38 : List Endpoint := [⟨137, true, (320669/1000000)⟩, ⟨234, true, (91733/250000)⟩, ⟨14, true, (82161/250000)⟩, ⟨467, true, (105717/1000000)⟩, ⟨357, true, (140117/1000000)⟩, ⟨167, true, (134669/1000000)⟩, ⟨356, true, (68457/500000)⟩, ⟨17, true, (35661/250000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 31, [45, 3, 5], ⟨146, true, (166693/500000)⟩⟩, ⟨.polynomial 32, [17, 43, 6], ⟨156, true, (34649/100000)⟩⟩, ⟨.polynomial 33, [3], ⟨123, true, (91733/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [43, 7, 60, 16, 37, 42], ⟨78, false, (633001/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [0, 36, 59, 22, 64, 15, 58], ⟨236, true, (63713/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [41, 4, 53, 14, 2, 58], ⟨126, true, (196849/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [42, 51, 6, 20, 14, 8], ⟨17, true, (71323/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [42, 5, 55, 13, 43, 53], ⟨146, false, (158369/250000)⟩⟩]
def state39 : List Endpoint := [⟨146, false, (158369/250000)⟩, ⟨17, true, (71323/500000)⟩, ⟨126, true, (196849/1000000)⟩, ⟨236, true, (63713/500000)⟩, ⟨78, false, (633001/1000000)⟩, ⟨123, true, (91733/250000)⟩, ⟨156, true, (34649/100000)⟩, ⟨146, true, (166693/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨146, false, (158369/250000)⟩, ⟨17, true, (71323/500000)⟩, ⟨126, true, (196849/1000000)⟩, ⟨236, true, (63713/500000)⟩, ⟨123, true, (91733/250000)⟩, ⟨137, true, (320669/1000000)⟩, ⟨346, true, (146507/1000000)⟩, ⟨179, true, (48333/500000)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (539861/1000000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 5, 8, 17, 29, 44, 45, 49, 50, 51, 52, 53, 55, 57, 58, 60, 61, 64, 66, 67] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 35, [21, 1, 14], ⟨14, true, (164323/500000)⟩⟩, ⟨.polynomial 45, [4, 19, 7], ⟨234, true, (366933/1000000)⟩⟩, ⟨.polynomial 11, [24, 19, 1, 6, 11], ⟨13, true, (211219/1000000)⟩⟩, ⟨.polynomial 37, [0, 17, 2, 8, 11], ⟨17, true, (142647/1000000)⟩⟩, ⟨.polynomial 46, [23, 14, 6, 17, 22, 11, 4], ⟨279, true, (122347/1000000)⟩⟩, ⟨.polynomial 25, [26, 1, 19], ⟨14, true, (328647/1000000)⟩⟩]
def state40 : List Endpoint := [⟨14, true, (328647/1000000)⟩, ⟨279, true, (122347/1000000)⟩, ⟨17, true, (142647/1000000)⟩, ⟨13, true, (211219/1000000)⟩, ⟨234, true, (366933/1000000)⟩, ⟨14, true, (164323/500000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def factor0 : Polynomial := [(1,[5]), (-1,[0]), ((-328647/1000000),[])]
def factor1 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-366933/1000000),[])]
def factor2 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor3 : Polynomial := [(1,[5]), (-1,[2, 5]), (1,[2, 3]), ((-347/500),[])]
def factor4 : Polynomial := [(-1,[6, 9]), (1,[2, 9]), (1,[7, 8]), (-1,[2, 7]), ((-93/1000),[])]
def factor5 : Polynomial := [(-1,[6, 9]), (1,[6]), (1,[4, 9]), (1,[7, 8]), (-1,[4, 7]), (-1,[8]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-122347/1000000),[])]
def factor7 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[5]),(-1,[3])]
def factor9 : Polynomial := [(1,[4]),(-1,[3])]
def factor10 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-347/500),[])]
def factor11 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state40, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨14, true, (328647/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((328647/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨234, true, (366933/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((366933/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨367, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,7)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨567, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (122347/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((122347/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.contact_order
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := hb (⟨58, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(68481/125000)), ((31/251),(457857/1000000)), ((542143/1000000),(220/251)), ((539877/1000000),(220/251)), ((539877/1000000),(220/251)), ((539877/1000000),(220/251)), ((89223/200000),(89059/125000)), ((43301/200000),(241431/500000)), ((61463/250000),(712477/1000000)), ((115879/250000),(156699/200000)), ((712763/1000000),1), ((31/251),(92307/200000)), ((31/251),(9591/20000)), ((710817/1000000),1)]

def box0 : Box := [((31/251),(68481/125000)), ((31/251),(457857/1000000)), ((542143/1000000),(220/251)), ((539877/1000000),(220/251)), ((539861/1000000),(220/251)), ((539861/1000000),(220/251)), ((89223/200000),(178123/250000)), ((43301/200000),(24157/50000)), ((61463/250000),(712477/1000000)), ((115879/250000),(156699/200000)), ((712763/1000000),1), ((31/251),(92309/200000)), ((31/251),(9591/20000)), ((710803/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(68481/125000)⟩, ⟨1,1,false,(457857/1000000)⟩, ⟨1,2,true,(542143/1000000)⟩, ⟨2,10,true,(712763/1000000)⟩, ⟨3,3,true,(539877/1000000)⟩, ⟨4,6,false,(178123/250000)⟩, ⟨5,8,false,(712477/1000000)⟩, ⟨6,8,true,(61463/250000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def cutGroup1 : List Cut := [⟨7,7,false,(241441/500000)⟩, ⟨8,5,true,(539877/1000000)⟩, ⟨9,4,true,(539877/1000000)⟩, ⟨10,11,false,(92307/200000)⟩, ⟨11,13,true,(710817/1000000)⟩, ⟨4,6,false,(89059/125000)⟩, ⟨7,7,false,(241431/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state40, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP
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
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hkept21 := retain_endpoints hstate20 retainChecked21
  have hstate21 := replayWithCorners_sound hs hx hr hkept21 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hkept25 := retain_endpoints hstate24 retainChecked25
  have hstate25 := replayWithCorners_sound hs hx hr hkept25 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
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
  have hkept37 := retain_endpoints hstate36 retainChecked37
  have hstate37 := replayWithCorners_sound hs hx hr hkept37 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hkept40 := retain_endpoints hstate39 retainChecked40
  have hstate40 := replayWithCorners_sound hs hx hr hkept40 checked40
  exact coordinate_bounds p hbox hs hstate40


end Stage1

theorem bounds_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRppmmm.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAEP
  have hbox := Stage0.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP
  exact Stage1.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.BoundsRppmmmpmm
