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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BCFSBoundsRpmmmp

/-! The scalar contradiction of the BC/FS route BoundsRpmmmpmpm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.BoundsRpmmmpmpm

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

def facts : List SFact := [Bracket.fact (7,8,1) false, Bracket.fact (5,6,2) false, Bracket.fact (7,8,5) true, Bracket.fact (7,2,4) true, Bracket.fact (6,2,1) false, Bracket.fact (6,9,8) false, Bracket.fact (7,0,4) true, Bracket.fact (1,6,8) true, Bracket.fact (6,0,3) true, Bracket.fact (5,6,8) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,8) false, Bracket.fact (6,0,9) false, Bracket.fact (6,0,4) false, Bracket.fact (4,6,9) false, Bracket.fact (2,1,7) false, Bracket.fact (0,7,8) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,6,8) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmmmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,5,7) true :: Bracket.fact (2,6,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,8) false hBPR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-107381655899/3451250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((127014951606953/1380500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,7,8) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((9464811469421/125500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((11042493100137/251000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (4,6,9) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  let tb12 := (Bracket.fact (7,0,4) true) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (5,6,8) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,8) false) :: (Bracket.fact (6,0,9) false) :: (Bracket.fact (6,0,4) false) :: tb4
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .central false, .hull 4, .hull 5, false, false⟩, ⟨6, .central false, .hull 2, .hull 3, false, false⟩, ⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨3, .central false, .hull 2, .hull 5, false, true⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩]) ht4 (by rfl)
  let tb18 := (Bracket.fact (7,8,1) false) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (7,2,4) true) :: (Bracket.fact (6,2,1) false) :: (Bracket.fact (6,9,8) false) :: tb12
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .central false, .hull 3, .hull 5, false, false⟩, ⟨7, .central false, .hull 2, .hull 3, false, false⟩, ⟨4, .hull 5, .central true, .hull 3, false, true⟩, ⟨5, .hull 6, .central true, .hull 4, false, true⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩]) ht12 (by rfl)
  exact ht18

def seeds : List Endpoint := [⟨159, false, (5983173/13805000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨258, false, (52706729033/63001000000)⟩, ⟨125, false, (52743206361/63001000000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨245, true, (10257793639/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨14, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmmp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,9) false (5983173/13805000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage1.terminalBox 5 1 9 false
              [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12])] ((5983173/13805000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (52706729033/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage1.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((52706729033/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (52743206361/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((52743206361/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,8) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage1.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,2,3) true (5983173/13805000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage1.terminalBox 0 2 3 true
              [(-1,[0, 1]), (1,[0, 2])] ((5983173/13805000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (10257793639/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage1.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-10257793639/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,0,4,1,8⟩
def clause : Clause := [[(1,[24, 128]), (-1,[12, 248]), (-1,[28, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,0,2,5,1⟩
def clause : Clause := [[(-1,[23, 135]), (1,[35, 123]), (-1,[13, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,5,6,7⟩
def clause : Clause := [[(-1,[35, 367]), (-1,[36, 357]), (1,[37, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨4,0,2,5,8⟩
def clause : Clause := [[(-1,[24, 458]), (-1,[45, 248]), (1,[48, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,2,5,1,7⟩
def clause : Clause := [[(-1,[245, 147]), (-1,[124, 457]), (1,[247, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(1,[25, 357]), (-1,[35, 257]), (-1,[57, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 0 5 2 3 1 7
def clause : Clause := [[(-1,[123, 57]), (-1,[137, 25]), (1,[127, 35]), (-1,[237, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 2 4 3 1 6 7
def clause : Clause := [[(-1,[136, 247]), (1,[167, 234]), (-1,[367, 124]), (-1,[137, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 2 6 0 3 4 5
def clause : Clause := [[(1,[34, 256]), (-1,[345, 26]), (-1,[45, 236]), (-1,[35, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 3 5 0 4 1 7
def clause : Clause := [[(-1,[14, 357]), (-1,[147, 35]), (-1,[17, 345]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (-1,[257, 14]), (-1,[57, 124]), (1,[27, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 6 8 0 3 4 5
def clause : Clause := [[(1,[34, 568]), (-1,[345, 68]), (-1,[45, 368]), (-1,[35, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 6 8 0 3 5 1
def clause : Clause := [[(1,[35, 168]), (-1,[135, 68]), (-1,[15, 368]), (-1,[13, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(-1,[136]), (-1,[367]), (1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [[(-1,[136]), (-1,[368]), (1,[138]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C22

namespace C23
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C23

namespace C24
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C24

namespace C25
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C25

namespace C26
def terms : SignedPoly := earSupportTerms (8,4,5,0,2) true (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C26

namespace C27
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.fan (0,2,8) 6
def clause : Clause := [[(1,[28]), (-1,[26]), (-1,[268]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.fan (2,4,8) 6
def clause : Clause := [[(1,[248]), (-1,[246]), (-1,[468]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.fan (3,1,7) 6
def clause : Clause := [[(1,[137]), (-1,[136]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.plucker ⟨4,2,3,5,1⟩
def clause : Clause := [[(-1,[234, 145]), (1,[245, 134]), (-1,[124, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.plucker ⟨1,0,2,3,5⟩
def clause : Clause := [[(-1,[12, 135]), (1,[13, 125]), (-1,[15, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 0 5 2 3 1 6
def clause : Clause := [[(-1,[123, 56]), (-1,[136, 25]), (1,[126, 35]), (-1,[236, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 0 6 2 4 5 8
def clause : Clause := [[(-1,[245, 68]), (-1,[458, 26]), (1,[258, 46]), (-1,[248, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 3 1 0 2 5 7
def clause : Clause := [[(-1,[25, 137]), (-1,[257, 13]), (-1,[57, 123]), (1,[27, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (-1,[456, 123]), (1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(-1,[35, 147]), (1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 1 7 3 4 5 8
def clause : Clause := [[(1,[345, 178]), (-1,[458, 137]), (-1,[358, 147]), (-1,[348, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 6 8 3 4 5 1
def clause : Clause := [[(-1,[345, 168]), (-1,[145, 368]), (-1,[135, 468]), (1,[134, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.plucker ⟨5,2,4,1,8⟩
def clause : Clause := [[(1,[245, 158]), (-1,[125, 458]), (-1,[258, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (3,5,1) 6
def clause : Clause := [[(1,[135]), (-1,[356]), (-1,[156]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.six 7 9 2 5 1 6
def clause : Clause := [[(-1,[125, 679]), (1,[156, 279]), (-1,[126, 579]), (-1,[256, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (-1,[569, 123]), (1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    signed_clause hs C22.terms (by simpa [C22.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C23.terms (by simpa [C23.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C24.terms (by
      have h := p.upper_area.1
      norm_num [C24.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C25.terms (by
      have h := p.upper_area.2
      norm_num [C25.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 8 4 5 0 2 true (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (8,4,5) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,0) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,0) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,0,2) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,0,2) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [16, 57, 35], ⟨37, false, (138099/200000)⟩⟩, ⟨.polynomial 1, [68, 59, 66, 63, 20], ⟨13, true, (106073/1000000)⟩⟩, ⟨.polynomial 2, [67, 45, 65, 47, 9], ⟨24, true, (85997/500000)⟩⟩, ⟨.polynomial 3, [70, 39, 1, 53, 19], ⟨123, true, (107401/1000000)⟩⟩, ⟨.polynomial 4, [66, 36, 65, 39, 3], ⟨356, true, (105997/1000000)⟩⟩, ⟨.polynomial 5, [2, 33, 65, 48, 15], ⟨48, true, (67997/500000)⟩⟩, ⟨.polynomial 6, [52, 33, 51, 35, 8], ⟨247, true, (94883/1000000)⟩⟩, ⟨.polynomial 7, [69, 49, 64, 57, 26], ⟨357, true, (131143/1000000)⟩⟩]
def state0 : List Endpoint := [⟨357, true, (131143/1000000)⟩, ⟨247, true, (94883/1000000)⟩, ⟨48, true, (67997/500000)⟩, ⟨356, true, (105997/1000000)⟩, ⟨123, true, (107401/1000000)⟩, ⟨24, true, (85997/500000)⟩, ⟨13, true, (106073/1000000)⟩, ⟨37, false, (138099/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [6, 31, 63, 44, 11], ⟨15, true, (21567/200000)⟩⟩, ⟨.polynomial 9, [5, 66, 42, 75, 57, 0, 25], ⟨127, true, (13453/100000)⟩⟩, ⟨.polynomial 10, [44, 3, 42, 55, 43, 54, 22], ⟨167, true, (112489/1000000)⟩⟩, ⟨.polynomial 11, [51, 75, 71, 60, 73, 55, 28], ⟨256, true, (24299/200000)⟩⟩, ⟨.polynomial 12, [71, 4, 39, 74, 68, 52, 18], ⟨47, true, (20131/200000)⟩⟩, ⟨.polynomial 13, [79, 40, 55, 72, 70, 58, 15], ⟨27, true, (128681/1000000)⟩⟩, ⟨.polynomial 14, [54, 67, 74, 45, 76, 39, 31], ⟨568, true, (24299/200000)⟩⟩, ⟨.polynomial 15, [51, 68, 6, 46, 13, 0, 31], ⟨168, true, (99781/1000000)⟩⟩]
def state1 : List Endpoint := [⟨168, true, (99781/1000000)⟩, ⟨568, true, (24299/200000)⟩, ⟨27, true, (128681/1000000)⟩, ⟨47, true, (20131/200000)⟩, ⟨256, true, (24299/200000)⟩, ⟨167, true, (112489/1000000)⟩, ⟨127, true, (13453/100000)⟩, ⟨15, true, (21567/200000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [2, 73, 58], ⟨25, true, (314681/1000000)⟩⟩, ⟨.polynomial 17, [4, 74, 46], ⟨45, true, (57331/200000)⟩⟩, ⟨.polynomial 18, [67, 6, 13], ⟨235, true, (80123/250000)⟩⟩, ⟨.polynomial 19, [61, 9, 43], ⟨125, true, (32053/100000)⟩⟩, ⟨.polynomial 20, [54, 52, 9], ⟨137, true, (298489/1000000)⟩⟩, ⟨.polynomial 21, [55, 52, 5], ⟨138, true, (285781/1000000)⟩⟩, ⟨.polynomial 22, [73], ⟨123, true, (279/1000)⟩⟩, ⟨.polynomial 23, [14], ⟨13, true, (21567/200000)⟩⟩]
def state2 : List Endpoint := [⟨13, true, (21567/200000)⟩, ⟨123, true, (279/1000)⟩, ⟨138, true, (285781/1000000)⟩, ⟨137, true, (298489/1000000)⟩, ⟨125, true, (32053/100000)⟩, ⟨235, true, (80123/250000)⟩, ⟨45, true, (57331/200000)⟩, ⟨25, true, (314681/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [54], ⟨134, false, (721/1000)⟩⟩, ⟨.polynomial 25, [61], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,3, true⟩, [45, 68, 83, 12, 93, 42], ⟨37, false, (627687/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 2,3, true⟩, [46, 69, 84, 13, 47, 38], ⟨237, false, (24337/40000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [47, 70, 85, 14, 90, 9], ⟨357, true, (27347/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [48, 71, 86, 15, 5, 6, 35], ⟨137, false, (147021/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [49, 72, 87, 16, 24, 73, 58], ⟨478, true, (15483/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [49, 72, 84, 95, 13, 77, 59], ⟨456, true, (135571/1000000)⟩⟩]
def state3 : List Endpoint := [⟨456, true, (135571/1000000)⟩, ⟨478, true, (15483/125000)⟩, ⟨137, false, (147021/250000)⟩, ⟨357, true, (27347/200000)⟩, ⟨237, false, (24337/40000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 3,5, false⟩, [5, 64, 86, 93, 94, 3], ⟨356, true, (30771/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [47, 62, 90, 20, 97, 77, 21], ⟨267, true, (24289/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [46, 72, 78, 83, 17, 96, 16], ⟨56, true, (348003/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [47, 73, 79, 84, 15, 71, 65], ⟨156, true, (34333/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [48, 74, 80, 85, 78, 7, 65], ⟨567, true, (49581/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [49, 75, 81, 86, 27, 16, 64], ⟨167, true, (127807/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [49, 5, 26, 87, 103, 14, 29], ⟨16, true, (3889/40000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [11, 71, 5, 88, 82, 76, 8], ⟨468, true, (31537/250000)⟩⟩]
def state4 : List Endpoint := [⟨468, true, (31537/250000)⟩, ⟨16, true, (3889/40000)⟩, ⟨167, true, (127807/1000000)⟩, ⟨567, true, (49581/500000)⟩, ⟨156, true, (34333/100000)⟩, ⟨56, true, (348003/1000000)⟩, ⟨267, true, (24289/250000)⟩, ⟨356, true, (30771/250000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨468, true, (31537/250000)⟩, ⟨16, true, (3889/40000)⟩, ⟨167, true, (127807/1000000)⟩, ⟨567, true, (49581/500000)⟩, ⟨156, true, (34333/100000)⟩, ⟨56, true, (348003/1000000)⟩, ⟨356, true, (30771/250000)⟩, ⟨456, true, (135571/1000000)⟩, ⟨137, false, (147021/250000)⟩, ⟨357, true, (27347/200000)⟩, ⟨237, false, (24337/40000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨138, true, (285781/1000000)⟩, ⟨137, true, (298489/1000000)⟩, ⟨125, true, (32053/100000)⟩, ⟨45, true, (57331/200000)⟩, ⟨25, true, (314681/1000000)⟩, ⟨168, true, (99781/1000000)⟩, ⟨256, true, (24299/200000)⟩, ⟨127, true, (13453/100000)⟩, ⟨15, true, (21567/200000)⟩, ⟨159, false, (5983173/13805000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨258, false, (52706729033/63001000000)⟩, ⟨125, false, (52743206361/63001000000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨28, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 7, 8, 10, 11, 12, 14, 15, 17, 18, 19, 20, 22, 23, 24, 28, 30, 31, 40, 41, 42, 43, 44, 45, 46, 48, 49, 51, 52, 53, 54, 55, 56, 57, 58, 59, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 74, 76, 77, 79, 80, 81, 82, 83, 84, 85, 87, 89, 91, 92, 93, 95, 97, 101, 102, 103, 105, 107] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [31, 44, 21, 58, 64, 56, 55], ⟨347, true, (87103/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,1, true⟩, [30, 5, 53, 7, 14, 17], ⟨126, true, (2239/15625)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,9, true⟩, [31, 6, 54, 8, 30, 25], ⟨569, false, (125643/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [32, 47, 18, 12, 76, 21, 75], ⟨27, true, (168493/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [12, 6, 55, 56, 59, 3], ⟨346, true, (47333/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [13, 7, 56, 57, 58, 14], ⟨356, true, (32843/250000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 0,2, false⟩, [33, 25, 56, 58, 79, 78, 77], ⟨26, true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,6, false⟩, [32, 51, 53, 55, 67, 27, 5], ⟨267, true, (10573/100000)⟩⟩]
def state5 : List Endpoint := [⟨267, true, (10573/100000)⟩, ⟨26, true, (118069/1000000)⟩, ⟨356, true, (32843/250000)⟩, ⟨346, true, (47333/500000)⟩, ⟨27, true, (168493/1000000)⟩, ⟨569, false, (125643/200000)⟩, ⟨126, true, (2239/15625)⟩, ⟨347, true, (87103/500000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [5, 49, 50, 11, 30, 9, 75], ⟨17, true, (95821/1000000)⟩⟩, ⟨.polynomial 26, [68, 48], ⟨48, true, (192177/1000000)⟩⟩, ⟨.polynomial 27, [6, 78, 68], ⟨25, true, (354493/1000000)⟩⟩, ⟨.polynomial 28, [4, 77, 68], ⟨28, true, (304069/1000000)⟩⟩, ⟨.polynomial 29, [75, 72, 7], ⟨234, true, (140333/500000)⟩⟩, ⟨.polynomial 30, [76, 5, 64], ⟨237, true, (29173/100000)⟩⟩, ⟨.polynomial 31, [74, 71, 14], ⟨248, true, (78037/250000)⟩⟩, ⟨.polynomial 32, [67, 66, 17], ⟨137, true, (313807/1000000)⟩⟩]
def state6 : List Endpoint := [⟨137, true, (313807/1000000)⟩, ⟨248, true, (78037/250000)⟩, ⟨237, true, (29173/100000)⟩, ⟨234, true, (140333/500000)⟩, ⟨28, true, (304069/1000000)⟩, ⟨25, true, (354493/1000000)⟩, ⟨48, true, (192177/1000000)⟩, ⟨17, true, (95821/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 33, [72, 30, 70, 69, 28], ⟨358, true, (138471/1000000)⟩⟩, ⟨.polynomial 34, [4, 66, 78, 73, 29], ⟨245, true, (181309/1000000)⟩⟩, ⟨.polynomial 35, [90, 71, 40, 31, 49], ⟨13, true, (113031/1000000)⟩⟩, ⟨.polynomial 8, [0, 62, 86, 72, 45], ⟨15, true, (108773/1000000)⟩⟩, ⟨.polynomial 36, [33, 25, 72, 9, 83, 0, 57], ⟨126, true, (19991/125000)⟩⟩, ⟨.polynomial 9, [34, 89, 5, 10, 7, 1, 58], ⟨127, true, (48181/250000)⟩⟩, ⟨.polynomial 37, [4, 88, 69, 15, 7, 27, 52], ⟨46, true, (40781/250000)⟩⟩, ⟨.polynomial 38, [12, 7, 81, 4, 91, 36, 52], ⟨27, true, (168513/1000000)⟩⟩]
def state7 : List Endpoint := [⟨27, true, (168513/1000000)⟩, ⟨46, true, (40781/250000)⟩, ⟨127, true, (48181/250000)⟩, ⟨126, true, (19991/125000)⟩, ⟨15, true, (108773/1000000)⟩, ⟨13, true, (113031/1000000)⟩, ⟨245, true, (181309/1000000)⟩, ⟨358, true, (138471/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 39, [6, 76, 31, 37, 84, 77, 36], ⟨256, true, (41341/250000)⟩⟩, ⟨.polynomial 40, [95, 71, 5, 24, 6, 73, 54], ⟨47, true, (6703/62500)⟩⟩, ⟨.polynomial 41, [73, 10, 9, 72, 80, 70, 37], ⟨178, true, (165721/1000000)⟩⟩, ⟨.polynomial 14, [83, 93, 44, 77, 97, 27, 65], ⟨568, true, (18719/125000)⟩⟩, ⟨.polynomial 15, [81, 94, 8, 78, 9, 0, 65], ⟨168, true, (104489/1000000)⟩⟩, ⟨.polynomial 42, [85, 0, 78, 79, 82, 29, 41], ⟨568, true, (17531/100000)⟩⟩, ⟨.polynomial 16, [6, 98, 88], ⟨25, true, (354513/1000000)⟩⟩, ⟨.polynomial 43, [100, 8, 26], ⟨34, true, (35079/100000)⟩⟩]
def state8 : List Endpoint := [⟨34, true, (35079/100000)⟩, ⟨25, true, (354513/1000000)⟩, ⟨568, true, (17531/100000)⟩, ⟨168, true, (104489/1000000)⟩, ⟨568, true, (18719/125000)⟩, ⟨178, true, (165721/1000000)⟩, ⟨47, true, (6703/62500)⟩, ⟨256, true, (41341/250000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨34, true, (35079/100000)⟩, ⟨25, true, (354513/1000000)⟩, ⟨568, true, (17531/100000)⟩, ⟨168, true, (104489/1000000)⟩, ⟨178, true, (165721/1000000)⟩, ⟨47, true, (6703/62500)⟩, ⟨256, true, (41341/250000)⟩, ⟨27, true, (168513/1000000)⟩, ⟨127, true, (48181/250000)⟩, ⟨126, true, (19991/125000)⟩, ⟨15, true, (108773/1000000)⟩, ⟨13, true, (113031/1000000)⟩, ⟨245, true, (181309/1000000)⟩, ⟨137, true, (313807/1000000)⟩, ⟨248, true, (78037/250000)⟩, ⟨234, true, (140333/500000)⟩, ⟨28, true, (304069/1000000)⟩, ⟨48, true, (192177/1000000)⟩, ⟨17, true, (95821/1000000)⟩, ⟨26, true, (118069/1000000)⟩, ⟨356, true, (32843/250000)⟩, ⟨346, true, (47333/500000)⟩, ⟨237, false, (24337/40000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨159, false, (5983173/13805000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨258, false, (52706729033/63001000000)⟩, ⟨125, false, (52743206361/63001000000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 5, 6, 7, 8, 10, 11, 12, 13, 14, 16, 17, 19, 20, 22, 23, 25, 26, 27, 42, 43, 44, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 94, 95, 97, 98, 99, 100, 101, 102, 104, 105] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 17, [5, 66, 49], ⟨45, true, (4582/15625)⟩⟩, ⟨.polynomial 18, [63, 7, 21], ⟨235, true, (48717/125000)⟩⟩, ⟨.polynomial 19, [61, 10, 47], ⟨125, true, (94681/250000)⟩⟩, ⟨.polynomial 44, [9, 61, 5], ⟨258, true, (216837/500000)⟩⟩, ⟨.polynomial 21, [57, 55, 7], ⟨138, true, (290489/1000000)⟩⟩, ⟨.polynomial 22, [20], ⟨123, true, (140333/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [47, 65, 72, 13, 6, 21, 63], ⟨347, true, (87661/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [48, 66, 73, 14, 75, 5], ⟨357, true, (36517/250000)⟩⟩]
def state9 : List Endpoint := [⟨357, true, (36517/250000)⟩, ⟨347, true, (87661/500000)⟩, ⟨123, true, (140333/500000)⟩, ⟨138, true, (290489/1000000)⟩, ⟨258, true, (216837/500000)⟩, ⟨125, true, (94681/250000)⟩, ⟨235, true, (48717/125000)⟩, ⟨45, true, (4582/15625)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [49, 67, 74, 15, 19, 2, 39], ⟨137, false, (587159/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [50, 68, 75, 16, 26, 23, 57], ⟨478, true, (4247/31250)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [50, 68, 74, 29, 9, 22, 58], ⟨456, true, (139623/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [49, 62, 75, 78, 29, 24, 15], ⟨167, true, (2224/15625)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [49, 61, 78, 17, 31, 72, 18], ⟨267, true, (53813/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [48, 34, 73, 75, 14, 81, 12], ⟨56, true, (179253/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [49, 35, 74, 76, 11, 68, 64], ⟨156, true, (175891/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [50, 36, 75, 77, 74, 7, 64], ⟨567, true, (100477/1000000)⟩⟩]
def state10 : List Endpoint := [⟨567, true, (100477/1000000)⟩, ⟨156, true, (175891/500000)⟩, ⟨56, true, (179253/500000)⟩, ⟨267, true, (53813/500000)⟩, ⟨167, true, (2224/15625)⟩, ⟨456, true, (139623/1000000)⟩, ⟨478, true, (4247/31250)⟩, ⟨137, false, (587159/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [50, 36, 22, 78, 85, 27, 26], ⟨16, true, (99347/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [39, 69, 4, 79, 31, 72, 7], ⟨468, true, (26611/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,9, true⟩, [49, 3, 71, 38, 48, 43], ⟨569, false, (625193/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [50, 64, 32, 11, 89, 20, 88], ⟨27, true, (46657/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [11, 8, 72, 73, 76, 13], ⟨346, true, (5937/62500)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [12, 9, 73, 74, 75, 13], ⟨356, true, (66529/500000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 0,2, false⟩, [51, 25, 73, 75, 92, 91, 38], ⟨26, true, (15181/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,6, false⟩, [50, 68, 70, 72, 83, 29, 32], ⟨267, true, (57753/500000)⟩⟩]
def state11 : List Endpoint := [⟨267, true, (57753/500000)⟩, ⟨26, true, (15181/125000)⟩, ⟨356, true, (66529/500000)⟩, ⟨346, true, (5937/62500)⟩, ⟨27, true, (46657/250000)⟩, ⟨569, false, (625193/1000000)⟩, ⟨468, true, (26611/200000)⟩, ⟨16, true, (99347/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [5, 66, 67, 8, 34, 7, 89], ⟨17, true, (9629/100000)⟩⟩, ⟨.polynomial 26, [39, 65], ⟨48, true, (215009/1000000)⟩⟩, ⟨.polynomial 27, [6, 92, 85], ⟨25, true, (93157/250000)⟩⟩, ⟨.polynomial 29, [89, 87, 6], ⟨234, true, (8781/31250)⟩⟩, ⟨.polynomial 30, [90, 4, 80], ⟨237, true, (150753/500000)⟩⟩, ⟨.polynomial 31, [89, 87, 11], ⟨248, true, (63811/200000)⟩⟩, ⟨.polynomial 32, [83, 82, 18], ⟨137, true, (20521/62500)⟩⟩, ⟨.polynomial 33, [88, 26, 86, 85, 55], ⟨358, true, (139277/1000000)⟩⟩]
def state12 : List Endpoint := [⟨358, true, (139277/1000000)⟩, ⟨137, true, (20521/62500)⟩, ⟨248, true, (63811/200000)⟩, ⟨237, true, (150753/500000)⟩, ⟨234, true, (8781/31250)⟩, ⟨25, true, (93157/250000)⟩, ⟨48, true, (215009/1000000)⟩, ⟨17, true, (9629/100000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨358, true, (139277/1000000)⟩, ⟨137, true, (20521/62500)⟩, ⟨248, true, (63811/200000)⟩, ⟨237, true, (150753/500000)⟩, ⟨234, true, (8781/31250)⟩, ⟨25, true, (93157/250000)⟩, ⟨48, true, (215009/1000000)⟩, ⟨17, true, (9629/100000)⟩, ⟨267, true, (57753/500000)⟩, ⟨26, true, (15181/125000)⟩, ⟨356, true, (66529/500000)⟩, ⟨346, true, (5937/62500)⟩, ⟨27, true, (46657/250000)⟩, ⟨468, true, (26611/200000)⟩, ⟨56, true, (179253/500000)⟩, ⟨456, true, (139623/1000000)⟩, ⟨347, true, (87661/500000)⟩, ⟨123, true, (140333/500000)⟩, ⟨258, true, (216837/500000)⟩, ⟨125, true, (94681/250000)⟩, ⟨568, true, (17531/100000)⟩, ⟨15, true, (108773/1000000)⟩, ⟨237, false, (24337/40000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨159, false, (5983173/13805000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨258, false, (52706729033/63001000000)⟩, ⟨125, false, (52743206361/63001000000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 18, 21, 25, 26, 28, 29, 34, 42, 54, 55, 56, 57, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 45, [19, 46, 18, 48, 26], ⟨245, true, (4653/25000)⟩⟩, ⟨.polynomial 35, [68, 53, 22, 18, 33], ⟨13, true, (2839/25000)⟩⟩, ⟨.polynomial 8, [0, 44, 65, 54, 30], ⟨15, true, (21769/200000)⟩⟩, ⟨.polynomial 36, [20, 17, 54, 8, 63, 0, 40], ⟨126, true, (33177/200000)⟩⟩, ⟨.polynomial 9, [21, 68, 5, 9, 7, 1, 41], ⟨127, true, (25851/125000)⟩⟩, ⟨.polynomial 37, [4, 67, 51, 14, 7, 19, 36], ⟨46, true, (85457/500000)⟩⟩, ⟨.polynomial 39, [5, 57, 21, 23, 64, 58, 30], ⟨256, true, (1343/8000)⟩⟩, ⟨.polynomial 40, [73, 52, 4, 23, 5, 54, 37], ⟨47, true, (107457/1000000)⟩⟩]
def state13 : List Endpoint := [⟨47, true, (107457/1000000)⟩, ⟨256, true, (1343/8000)⟩, ⟨46, true, (85457/500000)⟩, ⟨127, true, (25851/125000)⟩, ⟨126, true, (33177/200000)⟩, ⟨15, true, (21769/200000)⟩, ⟨13, true, (2839/25000)⟩, ⟨245, true, (4653/25000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 41, [54, 9, 8, 53, 61, 51, 31], ⟨178, true, (85191/500000)⟩⟩, ⟨.polynomial 15, [61, 71, 6, 58, 7, 29, 46], ⟨168, true, (53949/500000)⟩⟩, ⟨.polynomial 42, [65, 0, 58, 59, 62, 23, 34], ⟨568, true, (91271/500000)⟩⟩, ⟨.polynomial 43, [76, 5, 22], ⟨34, true, (179453/500000)⟩⟩, ⟨.polynomial 17, [4, 76, 59], ⟨45, true, (293457/1000000)⟩⟩, ⟨.polynomial 18, [73, 6, 23], ⟨235, true, (393933/1000000)⟩⟩, ⟨.polynomial 19, [71, 9, 57], ⟨125, true, (49101/125000)⟩⟩, ⟨.polynomial 44, [8, 71, 4], ⟨258, true, (443417/1000000)⟩⟩]
def state14 : List Endpoint := [⟨258, true, (443417/1000000)⟩, ⟨125, true, (49101/125000)⟩, ⟨235, true, (393933/1000000)⟩, ⟨45, true, (293457/1000000)⟩, ⟨34, true, (179453/500000)⟩, ⟨568, true, (91271/500000)⟩, ⟨168, true, (53949/500000)⟩, ⟨178, true, (85191/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 21, [67, 65, 6], ⟨138, true, (146949/500000)⟩⟩, ⟨.polynomial 22, [21], ⟨123, true, (8781/31250)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [57, 75, 82, 30, 6, 22, 73], ⟨347, true, (8823/50000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [58, 76, 83, 31, 85, 5], ⟨357, true, (73317/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [59, 77, 84, 32, 18, 2, 50], ⟨137, false, (587043/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [60, 78, 85, 33, 27, 23, 67], ⟨478, true, (17489/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [60, 78, 84, 31, 9, 21, 68], ⟨456, true, (70217/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [59, 72, 85, 88, 30, 24, 14], ⟨167, true, (72877/500000)⟩⟩]
def state15 : List Endpoint := [⟨167, true, (72877/500000)⟩, ⟨456, true, (70217/500000)⟩, ⟨478, true, (17489/125000)⟩, ⟨137, false, (587043/1000000)⟩, ⟨357, true, (73317/500000)⟩, ⟨347, true, (8823/50000)⟩, ⟨123, true, (8781/31250)⟩, ⟨138, true, (146949/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [58, 35, 82, 84, 29, 90, 11], ⟨56, true, (361293/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [59, 36, 83, 85, 10, 77, 73], ⟨156, true, (176929/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [60, 37, 84, 86, 83, 6, 73], ⟨567, true, (100557/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [60, 37, 20, 87, 94, 25, 24], ⟨16, true, (4977/50000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [50, 78, 36, 88, 30, 81, 6], ⟨468, true, (33681/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [59, 3, 80, 39, 97, 34, 96], ⟨26, true, (122669/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,9, true⟩, [60, 4, 81, 40, 59, 55], ⟨569, false, (312289/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [61, 74, 32, 11, 99, 36, 98], ⟨27, true, (197749/1000000)⟩⟩]
def state16 : List Endpoint := [⟨27, true, (197749/1000000)⟩, ⟨569, false, (312289/500000)⟩, ⟨26, true, (122669/1000000)⟩, ⟨468, true, (33681/250000)⟩, ⟨16, true, (4977/50000)⟩, ⟨567, true, (100557/1000000)⟩, ⟨156, true, (176929/500000)⟩, ⟨56, true, (361293/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨27, true, (197749/1000000)⟩, ⟨569, false, (312289/500000)⟩, ⟨26, true, (122669/1000000)⟩, ⟨468, true, (33681/250000)⟩, ⟨16, true, (4977/50000)⟩, ⟨567, true, (100557/1000000)⟩, ⟨56, true, (361293/1000000)⟩, ⟨167, true, (72877/500000)⟩, ⟨456, true, (70217/500000)⟩, ⟨137, false, (587043/1000000)⟩, ⟨357, true, (73317/500000)⟩, ⟨347, true, (8823/50000)⟩, ⟨123, true, (8781/31250)⟩, ⟨138, true, (146949/500000)⟩, ⟨258, true, (443417/1000000)⟩, ⟨125, true, (49101/125000)⟩, ⟨568, true, (91271/500000)⟩, ⟨256, true, (1343/8000)⟩, ⟨46, true, (85457/500000)⟩, ⟨126, true, (33177/200000)⟩, ⟨15, true, (21769/200000)⟩, ⟨248, true, (63811/200000)⟩, ⟨237, false, (24337/40000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨159, false, (5983173/13805000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨258, false, (52706729033/63001000000)⟩, ⟨125, false, (52743206361/63001000000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 21, 25, 26, 28, 29, 34, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [9, 7, 50, 51, 54, 11], ⟨346, true, (95191/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [10, 8, 51, 52, 53, 11], ⟨356, true, (66587/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [29, 45, 47, 49, 20, 8, 6], ⟨67, true, (30673/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,6, false⟩, [30, 46, 48, 50, 61, 20, 22], ⟨267, true, (58437/500000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [5, 44, 45, 9, 24, 8, 67], ⟨17, true, (96333/1000000)⟩⟩, ⟨.polynomial 26, [26, 43], ⟨48, true, (219767/1000000)⟩⟩, ⟨.polynomial 27, [6, 70, 63], ⟨25, true, (383749/1000000)⟩⟩, ⟨.polynomial 46, [72, 4, 57], ⟨37, true, (67873/200000)⟩⟩]
def state17 : List Endpoint := [⟨37, true, (67873/200000)⟩, ⟨25, true, (383749/1000000)⟩, ⟨48, true, (219767/1000000)⟩, ⟨17, true, (96333/1000000)⟩, ⟨267, true, (58437/500000)⟩, ⟨67, true, (30673/200000)⟩, ⟨356, true, (66587/500000)⟩, ⟨346, true, (95191/1000000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 29, [68, 66, 7], ⟨234, true, (281191/1000000)⟩⟩, ⟨.polynomial 30, [69, 5, 59], ⟨237, true, (151437/500000)⟩⟩, ⟨.polynomial 31, [68, 66, 13], ⟨248, true, (80181/250000)⟩⟩, ⟨.polynomial 32, [62, 61, 18], ⟨137, true, (165877/500000)⟩⟩, ⟨.polynomial 33, [67, 25, 65, 64, 36], ⟨358, true, (139861/1000000)⟩⟩, ⟨.polynomial 45, [28, 59, 27, 61, 39], ⟨245, true, (190919/1000000)⟩⟩, ⟨.polynomial 35, [81, 66, 34, 26, 46], ⟨13, true, (113627/1000000)⟩⟩, ⟨.polynomial 8, [0, 57, 78, 67, 43], ⟨15, true, (54427/500000)⟩⟩]
def state18 : List Endpoint := [⟨15, true, (54427/500000)⟩, ⟨13, true, (113627/1000000)⟩, ⟨245, true, (190919/1000000)⟩, ⟨358, true, (139861/1000000)⟩, ⟨137, true, (165877/500000)⟩, ⟨248, true, (80181/250000)⟩, ⟨237, true, (151437/500000)⟩, ⟨234, true, (281191/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 8, [1, 58, 79, 68, 51], ⟨139, true, (113803/1000000)⟩⟩, ⟨.polynomial 36, [29, 23, 68, 10, 77, 1, 54], ⟨126, true, (168093/1000000)⟩⟩, ⟨.polynomial 9, [30, 82, 6, 11, 8, 2, 55], ⟨127, true, (106339/500000)⟩⟩, ⟨.polynomial 37, [5, 81, 65, 21, 8, 25, 50], ⟨46, true, (86683/500000)⟩⟩, ⟨.polynomial 39, [6, 71, 28, 32, 78, 72, 44], ⟨256, true, (84437/500000)⟩⟩, ⟨.polynomial 40, [87, 66, 5, 32, 6, 68, 51], ⟨47, true, (107607/1000000)⟩⟩, ⟨.polynomial 41, [68, 10, 9, 67, 75, 65, 45], ⟨178, true, (85799/500000)⟩⟩, ⟨.polynomial 15, [75, 85, 7, 72, 8, 39, 60], ⟨168, true, (2177/20000)⟩⟩]
def state19 : List Endpoint := [⟨168, true, (2177/20000)⟩, ⟨178, true, (85799/500000)⟩, ⟨47, true, (107607/1000000)⟩, ⟨256, true, (84437/500000)⟩, ⟨46, true, (86683/500000)⟩, ⟨127, true, (106339/500000)⟩, ⟨126, true, (168093/1000000)⟩, ⟨139, true, (113803/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 42, [79, 0, 72, 73, 76, 27, 48], ⟨568, true, (23039/125000)⟩⟩, ⟨.polynomial 43, [90, 5, 24], ⟨34, true, (361557/1000000)⟩⟩, ⟨.polynomial 17, [4, 90, 73], ⟨45, true, (293607/1000000)⟩⟩, ⟨.polynomial 18, [87, 6, 25], ⟨235, true, (49381/125000)⟩⟩, ⟨.polynomial 19, [85, 9, 71], ⟨125, true, (199339/500000)⟩⟩, ⟨.polynomial 44, [8, 85, 4], ⟨258, true, (223093/500000)⟩⟩, ⟨.polynomial 21, [81, 79, 6], ⟨138, true, (5897/20000)⟩⟩, ⟨.polynomial 22, [22], ⟨123, true, (281191/1000000)⟩⟩]
def state20 : List Endpoint := [⟨123, true, (281191/1000000)⟩, ⟨138, true, (5897/20000)⟩, ⟨258, true, (223093/500000)⟩, ⟨125, true, (199339/500000)⟩, ⟨235, true, (49381/125000)⟩, ⟨45, true, (293607/1000000)⟩, ⟨34, true, (361557/1000000)⟩, ⟨568, true, (23039/125000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [71, 89, 96, 32, 6, 23, 87], ⟨347, true, (44211/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [72, 90, 97, 33, 99, 5], ⟨357, true, (4587/31250)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [73, 91, 98, 34, 19, 2, 64], ⟨137, false, (9172/15625)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [74, 92, 99, 35, 29, 24, 81], ⟨478, true, (140779/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [74, 92, 98, 38, 9, 22, 82], ⟨456, true, (70617/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [74, 3, 101, 29, 100, 20, 79], ⟨179, true, (95207/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [74, 87, 100, 103, 33, 26, 15], ⟨167, true, (36633/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [73, 38, 97, 99, 32, 105, 12], ⟨56, true, (90757/250000)⟩⟩]
def state21 : List Endpoint := [⟨56, true, (90757/250000)⟩, ⟨167, true, (36633/250000)⟩, ⟨179, true, (95207/1000000)⟩, ⟨456, true, (70617/500000)⟩, ⟨478, true, (140779/1000000)⟩, ⟨137, false, (9172/15625)⟩, ⟨357, true, (4587/31250)⟩, ⟨347, true, (44211/250000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨56, true, (90757/250000)⟩, ⟨167, true, (36633/250000)⟩, ⟨179, true, (95207/1000000)⟩, ⟨456, true, (70617/500000)⟩, ⟨478, true, (140779/1000000)⟩, ⟨137, false, (9172/15625)⟩, ⟨357, true, (4587/31250)⟩, ⟨347, true, (44211/250000)⟩, ⟨123, true, (281191/1000000)⟩, ⟨138, true, (5897/20000)⟩, ⟨258, true, (223093/500000)⟩, ⟨125, true, (199339/500000)⟩, ⟨568, true, (23039/125000)⟩, ⟨256, true, (84437/500000)⟩, ⟨126, true, (168093/1000000)⟩, ⟨15, true, (54427/500000)⟩, ⟨13, true, (113627/1000000)⟩, ⟨137, true, (165877/500000)⟩, ⟨248, true, (80181/250000)⟩, ⟨25, true, (383749/1000000)⟩, ⟨267, true, (58437/500000)⟩, ⟨356, true, (66587/500000)⟩, ⟨346, true, (95191/1000000)⟩, ⟨237, false, (24337/40000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨159, false, (5983173/13805000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨258, false, (52706729033/63001000000)⟩, ⟨125, false, (52743206361/63001000000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 15, 19, 22, 24, 25, 28, 29, 33, 36, 38, 39, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [35, 22, 59, 61, 11, 53, 49], ⟨156, true, (354739/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [36, 23, 60, 62, 59, 7, 49], ⟨567, true, (50289/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [36, 23, 15, 63, 70, 18, 17], ⟨16, true, (1556/15625)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [26, 54, 23, 64, 21, 57, 7], ⟨468, true, (135111/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [35, 3, 56, 25, 73, 23, 72], ⟨26, true, (123849/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,9, true⟩, [36, 4, 57, 26, 35, 31], ⟨569, false, (78067/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [37, 50, 23, 12, 75, 25, 74], ⟨27, true, (25381/125000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [12, 8, 58, 59, 62, 14], ⟨346, true, (47629/500000)⟩⟩]
def state22 : List Endpoint := [⟨346, true, (47629/500000)⟩, ⟨27, true, (25381/125000)⟩, ⟨569, false, (78067/125000)⟩, ⟨26, true, (123849/1000000)⟩, ⟨468, true, (135111/1000000)⟩, ⟨16, true, (1556/15625)⟩, ⟨567, true, (50289/500000)⟩, ⟨156, true, (354739/1000000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [13, 9, 59, 60, 61, 14], ⟨356, true, (26641/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,6, false⟩, [37, 53, 55, 57, 68, 22, 23], ⟨267, true, (7337/62500)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [4, 51, 52, 8, 25, 7, 74], ⟨17, true, (96341/1000000)⟩⟩, ⟨.polynomial 26, [29, 50], ⟨48, true, (220917/1000000)⟩⟩, ⟨.polynomial 27, [5, 77, 70], ⟨25, true, (48631/125000)⟩⟩, ⟨.polynomial 29, [74, 72, 5], ⟨234, true, (140629/500000)⟩⟩, ⟨.polynomial 30, [75, 4, 65], ⟨237, true, (9481/31250)⟩⟩, ⟨.polynomial 31, [74, 72, 11], ⟨248, true, (321111/1000000)⟩⟩]
def state23 : List Endpoint := [⟨248, true, (321111/1000000)⟩, ⟨237, true, (9481/31250)⟩, ⟨234, true, (140629/500000)⟩, ⟨25, true, (48631/125000)⟩, ⟨48, true, (220917/1000000)⟩, ⟨17, true, (96341/1000000)⟩, ⟨267, true, (7337/62500)⟩, ⟨356, true, (26641/200000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 32, [68, 67, 17], ⟨137, true, (83133/250000)⟩⟩, ⟨.polynomial 33, [73, 26, 71, 70, 42], ⟨358, true, (17503/125000)⟩⟩, ⟨.polynomial 45, [29, 65, 28, 67, 45], ⟨245, true, (19249/100000)⟩⟩, ⟨.polynomial 35, [87, 72, 34, 27, 52], ⟨13, true, (14207/125000)⟩⟩, ⟨.polynomial 8, [0, 63, 84, 73, 49], ⟨15, true, (108857/1000000)⟩⟩, ⟨.polynomial 36, [29, 21, 73, 8, 82, 0, 59], ⟨126, true, (84647/500000)⟩⟩, ⟨.polynomial 9, [30, 87, 5, 9, 7, 1, 60], ⟨127, true, (53779/250000)⟩⟩, ⟨.polynomial 37, [4, 86, 70, 18, 7, 23, 55], ⟨46, true, (34901/200000)⟩⟩]
def state24 : List Endpoint := [⟨46, true, (34901/200000)⟩, ⟨127, true, (53779/250000)⟩, ⟨126, true, (84647/500000)⟩, ⟨15, true, (108857/1000000)⟩, ⟨13, true, (14207/125000)⟩, ⟨245, true, (19249/100000)⟩, ⟨358, true, (17503/125000)⟩, ⟨137, true, (83133/250000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 39, [5, 76, 27, 32, 83, 77, 49], ⟨256, true, (169427/1000000)⟩⟩, ⟨.polynomial 40, [92, 71, 4, 32, 5, 73, 56], ⟨47, true, (107659/1000000)⟩⟩, ⟨.polynomial 41, [73, 9, 8, 72, 80, 70, 50], ⟨178, true, (42971/250000)⟩⟩, ⟨.polynomial 15, [80, 90, 6, 77, 7, 39, 65], ⟨168, true, (54543/500000)⟩⟩, ⟨.polynomial 42, [84, 0, 77, 78, 81, 24, 53], ⟨568, true, (7389/40000)⟩⟩, ⟨.polynomial 43, [95, 5, 21], ⟨34, true, (362763/1000000)⟩⟩, ⟨.polynomial 17, [4, 95, 78], ⟨45, true, (293659/1000000)⟩⟩, ⟨.polynomial 18, [92, 6, 22], ⟨235, true, (24727/62500)⟩⟩]
def state25 : List Endpoint := [⟨235, true, (24727/62500)⟩, ⟨45, true, (293659/1000000)⟩, ⟨34, true, (362763/1000000)⟩, ⟨568, true, (7389/40000)⟩, ⟨168, true, (54543/500000)⟩, ⟨178, true, (42971/250000)⟩, ⟨47, true, (107659/1000000)⟩, ⟨256, true, (169427/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 19, [90, 9, 76], ⟨125, true, (100279/250000)⟩⟩, ⟨.polynomial 44, [8, 90, 4], ⟨258, true, (27947/62500)⟩⟩, ⟨.polynomial 21, [86, 84, 6], ⟨138, true, (147543/500000)⟩⟩, ⟨.polynomial 22, [21], ⟨123, true, (140629/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [76, 94, 101, 29, 6, 22, 92], ⟨347, true, (35403/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [77, 95, 102, 30, 104, 5], ⟨357, true, (146863/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [78, 96, 103, 31, 18, 2, 69], ⟨137, false, (117399/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [79, 97, 104, 32, 27, 23, 86], ⟨478, true, (70493/500000)⟩⟩]
def state26 : List Endpoint := [⟨478, true, (70493/500000)⟩, ⟨137, false, (117399/200000)⟩, ⟨357, true, (146863/1000000)⟩, ⟨347, true, (35403/200000)⟩, ⟨123, true, (140629/500000)⟩, ⟨138, true, (147543/500000)⟩, ⟨258, true, (27947/62500)⟩, ⟨125, true, (100279/250000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨478, true, (70493/500000)⟩, ⟨137, false, (117399/200000)⟩, ⟨357, true, (146863/1000000)⟩, ⟨347, true, (35403/200000)⟩, ⟨123, true, (140629/500000)⟩, ⟨138, true, (147543/500000)⟩, ⟨258, true, (27947/62500)⟩, ⟨125, true, (100279/250000)⟩, ⟨45, true, (293659/1000000)⟩, ⟨568, true, (7389/40000)⟩, ⟨178, true, (42971/250000)⟩, ⟨256, true, (169427/1000000)⟩, ⟨46, true, (34901/200000)⟩, ⟨126, true, (84647/500000)⟩, ⟨15, true, (108857/1000000)⟩, ⟨13, true, (14207/125000)⟩, ⟨245, true, (19249/100000)⟩, ⟨137, true, (83133/250000)⟩, ⟨248, true, (321111/1000000)⟩, ⟨25, true, (48631/125000)⟩, ⟨17, true, (96341/1000000)⟩, ⟨267, true, (7337/62500)⟩, ⟨356, true, (26641/200000)⟩, ⟨346, true, (47629/500000)⟩, ⟨26, true, (123849/1000000)⟩, ⟨179, true, (95207/1000000)⟩, ⟨237, false, (24337/40000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨159, false, (5983173/13805000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨258, false, (52706729033/63001000000)⟩, ⟨125, false, (52743206361/63001000000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 13, 15, 16, 18, 19, 20, 21, 23, 24, 27, 29, 30, 31, 32, 35, 42, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [42, 60, 66, 24, 8, 16, 50], ⟨456, true, (17687/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [41, 54, 67, 70, 21, 18, 11], ⟨167, true, (146709/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [40, 25, 64, 66, 21, 72, 10], ⟨56, true, (363839/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [41, 26, 65, 67, 10, 59, 55], ⟨156, true, (355103/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [42, 27, 66, 68, 65, 6, 55], ⟨567, true, (100589/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [42, 27, 16, 69, 76, 20, 19], ⟨16, true, (49803/500000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [32, 60, 27, 70, 24, 63, 6], ⟨468, true, (67601/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [41, 3, 62, 29, 79, 26, 78], ⟨26, true, (31103/250000)⟩⟩]
def state27 : List Endpoint := [⟨26, true, (31103/250000)⟩, ⟨468, true, (67601/500000)⟩, ⟨16, true, (49803/500000)⟩, ⟨567, true, (100589/1000000)⟩, ⟨156, true, (355103/1000000)⟩, ⟨56, true, (363839/1000000)⟩, ⟨167, true, (146709/1000000)⟩, ⟨456, true, (17687/125000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 5,9, true⟩, [42, 4, 63, 30, 41, 37], ⟨569, false, (24981/40000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [43, 56, 26, 11, 81, 28, 80], ⟨27, true, (205317/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [11, 8, 64, 65, 68, 13], ⟨346, true, (95287/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [12, 9, 65, 66, 67, 13], ⟨356, true, (133221/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [43, 59, 61, 63, 24, 9, 6], ⟨67, true, (154401/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,6, false⟩, [44, 60, 62, 64, 75, 24, 26], ⟨267, true, (4707/40000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [5, 58, 59, 9, 28, 8, 81], ⟨17, true, (19269/200000)⟩⟩, ⟨.polynomial 26, [33, 57], ⟨48, true, (221183/1000000)⟩⟩]
def state28 : List Endpoint := [⟨48, true, (221183/1000000)⟩, ⟨17, true, (19269/200000)⟩, ⟨267, true, (4707/40000)⟩, ⟨67, true, (154401/1000000)⟩, ⟨356, true, (133221/1000000)⟩, ⟨346, true, (95287/1000000)⟩, ⟨27, true, (205317/1000000)⟩, ⟨569, false, (24981/40000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 27, [6, 84, 77], ⟨25, true, (391317/1000000)⟩⟩, ⟨.polynomial 46, [86, 4, 71], ⟨37, true, (340401/1000000)⟩⟩, ⟨.polynomial 29, [82, 80, 7], ⟨234, true, (281287/1000000)⟩⟩, ⟨.polynomial 30, [83, 5, 73], ⟨237, true, (12147/40000)⟩⟩, ⟨.polynomial 31, [82, 80, 13], ⟨248, true, (160601/500000)⟩⟩, ⟨.polynomial 32, [76, 75, 19], ⟨137, true, (332709/1000000)⟩⟩, ⟨.polynomial 33, [81, 27, 79, 78, 50], ⟨358, true, (28013/200000)⟩⟩, ⟨.polynomial 45, [30, 73, 29, 75, 53], ⟨245, true, (193081/1000000)⟩⟩]
def state29 : List Endpoint := [⟨245, true, (193081/1000000)⟩, ⟨358, true, (28013/200000)⟩, ⟨137, true, (332709/1000000)⟩, ⟨248, true, (160601/500000)⟩, ⟨237, true, (12147/40000)⟩, ⟨234, true, (281287/1000000)⟩, ⟨37, true, (340401/1000000)⟩, ⟨25, true, (391317/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 35, [95, 80, 38, 28, 60], ⟨13, true, (22733/200000)⟩⟩, ⟨.polynomial 8, [0, 71, 92, 81, 57], ⟨15, true, (108859/1000000)⟩⟩, ⟨.polynomial 36, [30, 23, 81, 9, 90, 0, 67], ⟨126, true, (169823/1000000)⟩⟩, ⟨.polynomial 9, [31, 95, 5, 10, 7, 1, 68], ⟨127, true, (108049/500000)⟩⟩, ⟨.polynomial 37, [4, 94, 78, 20, 7, 25, 63], ⟨46, true, (21873/125000)⟩⟩, ⟨.polynomial 39, [5, 84, 28, 33, 91, 85, 57], ⟨256, true, (169619/1000000)⟩⟩, ⟨.polynomial 40, [100, 79, 4, 33, 5, 81, 64], ⟨47, true, (107681/1000000)⟩⟩, ⟨.polynomial 41, [81, 9, 8, 80, 88, 78, 58], ⟨178, true, (3439/20000)⟩⟩]
def state30 : List Endpoint := [⟨178, true, (3439/20000)⟩, ⟨47, true, (107681/1000000)⟩, ⟨256, true, (169619/1000000)⟩, ⟨46, true, (21873/125000)⟩, ⟨127, true, (108049/500000)⟩, ⟨126, true, (169823/1000000)⟩, ⟨15, true, (108859/1000000)⟩, ⟨13, true, (22733/200000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨178, true, (3439/20000)⟩, ⟨47, true, (107681/1000000)⟩, ⟨256, true, (169619/1000000)⟩, ⟨46, true, (21873/125000)⟩, ⟨127, true, (108049/500000)⟩, ⟨126, true, (169823/1000000)⟩, ⟨15, true, (108859/1000000)⟩, ⟨13, true, (22733/200000)⟩, ⟨245, true, (193081/1000000)⟩, ⟨137, true, (332709/1000000)⟩, ⟨248, true, (160601/500000)⟩, ⟨234, true, (281287/1000000)⟩, ⟨37, true, (340401/1000000)⟩, ⟨25, true, (391317/1000000)⟩, ⟨48, true, (221183/1000000)⟩, ⟨17, true, (19269/200000)⟩, ⟨267, true, (4707/40000)⟩, ⟨356, true, (133221/1000000)⟩, ⟨346, true, (95287/1000000)⟩, ⟨27, true, (205317/1000000)⟩, ⟨26, true, (31103/250000)⟩, ⟨468, true, (67601/500000)⟩, ⟨568, true, (7389/40000)⟩, ⟨179, true, (95207/1000000)⟩, ⟨237, false, (24337/40000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨159, false, (5983173/13805000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨258, false, (52706729033/63001000000)⟩, ⟨125, false, (52743206361/63001000000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 13, 14, 15, 16, 17, 18, 20, 21, 22, 24, 25, 41, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 15, [54, 64, 6, 51, 7, 22, 39], ⟨168, true, (54571/500000)⟩⟩, ⟨.polynomial 42, [58, 0, 51, 52, 55, 22, 27], ⟨568, true, (92411/500000)⟩⟩, ⟨.polynomial 43, [69, 5, 20], ⟨34, true, (363271/1000000)⟩⟩, ⟨.polynomial 17, [4, 69, 52], ⟨45, true, (293681/1000000)⟩⟩, ⟨.polynomial 18, [66, 6, 21], ⟨235, true, (1237/3125)⟩⟩, ⟨.polynomial 19, [64, 9, 50], ⟨125, true, (201049/500000)⟩⟩, ⟨.polynomial 44, [8, 64, 4], ⟨258, true, (447441/1000000)⟩⟩, ⟨.polynomial 21, [60, 58, 6], ⟨138, true, (147571/500000)⟩⟩]
def state31 : List Endpoint := [⟨138, true, (147571/500000)⟩, ⟨258, true, (447441/1000000)⟩, ⟨125, true, (201049/500000)⟩, ⟨235, true, (1237/3125)⟩, ⟨45, true, (293681/1000000)⟩, ⟨34, true, (363271/1000000)⟩, ⟨568, true, (92411/500000)⟩, ⟨168, true, (54571/500000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 22, [19], ⟨123, true, (281287/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [50, 68, 75, 28, 6, 20, 66], ⟨347, true, (2767/15625)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [51, 69, 76, 29, 78, 5], ⟨357, true, (146891/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [52, 70, 77, 30, 18, 2, 43], ⟨137, false, (58699/100000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [53, 71, 78, 31, 26, 22, 60], ⟨478, true, (70517/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [53, 71, 77, 33, 9, 21, 61], ⟨456, true, (28319/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [52, 65, 78, 81, 29, 23, 14], ⟨167, true, (146751/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [51, 33, 75, 77, 28, 83, 11], ⟨56, true, (182093/500000)⟩⟩]
def state32 : List Endpoint := [⟨56, true, (182093/500000)⟩, ⟨167, true, (146751/1000000)⟩, ⟨456, true, (28319/200000)⟩, ⟨478, true, (70517/500000)⟩, ⟨137, false, (58699/100000)⟩, ⟨357, true, (146891/1000000)⟩, ⟨347, true, (2767/15625)⟩, ⟨123, true, (281287/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [52, 34, 76, 78, 35, 28, 17], ⟨67, true, (15457/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [53, 35, 77, 79, 11, 71, 67], ⟨156, true, (1421/4000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [54, 36, 78, 80, 77, 7, 67], ⟨567, true, (100593/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [54, 36, 21, 81, 88, 26, 25], ⟨16, true, (99613/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [44, 72, 36, 82, 30, 75, 7], ⟨468, true, (135223/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [53, 3, 74, 38, 91, 34, 90], ⟨26, true, (31163/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,9, true⟩, [54, 4, 75, 39, 53, 49], ⟨569, false, (624519/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [55, 68, 32, 12, 93, 36, 92], ⟨27, true, (103119/500000)⟩⟩]
def state33 : List Endpoint := [⟨27, true, (103119/500000)⟩, ⟨569, false, (624519/1000000)⟩, ⟨26, true, (31163/250000)⟩, ⟨468, true, (135223/1000000)⟩, ⟨16, true, (99613/1000000)⟩, ⟨567, true, (100593/1000000)⟩, ⟨156, true, (1421/4000)⟩, ⟨67, true, (15457/100000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [12, 9, 76, 77, 80, 14], ⟨346, true, (95299/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [13, 10, 77, 78, 79, 14], ⟨356, true, (66613/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,6, false⟩, [55, 71, 73, 75, 86, 28, 31], ⟨267, true, (3681/31250)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [4, 69, 70, 8, 33, 7, 92], ⟨17, true, (48173/500000)⟩⟩, ⟨.polynomial 26, [38, 68], ⟨48, true, (110623/500000)⟩⟩, ⟨.polynomial 27, [5, 95, 88], ⟨25, true, (196119/500000)⟩⟩, ⟨.polynomial 46, [97, 13, 82], ⟨37, true, (34057/100000)⟩⟩, ⟨.polynomial 29, [93, 91, 6], ⟨234, true, (281299/1000000)⟩⟩]
def state34 : List Endpoint := [⟨234, true, (281299/1000000)⟩, ⟨37, true, (34057/100000)⟩, ⟨25, true, (196119/500000)⟩, ⟨48, true, (110623/500000)⟩, ⟨17, true, (48173/500000)⟩, ⟨267, true, (3681/31250)⟩, ⟨356, true, (66613/500000)⟩, ⟨346, true, (95299/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨234, true, (281299/1000000)⟩, ⟨37, true, (34057/100000)⟩, ⟨25, true, (196119/500000)⟩, ⟨48, true, (110623/500000)⟩, ⟨17, true, (48173/500000)⟩, ⟨267, true, (3681/31250)⟩, ⟨356, true, (66613/500000)⟩, ⟨346, true, (95299/1000000)⟩, ⟨27, true, (103119/500000)⟩, ⟨26, true, (31163/250000)⟩, ⟨468, true, (135223/1000000)⟩, ⟨56, true, (182093/500000)⟩, ⟨167, true, (146751/1000000)⟩, ⟨456, true, (28319/200000)⟩, ⟨347, true, (2767/15625)⟩, ⟨123, true, (281287/1000000)⟩, ⟨138, true, (147571/500000)⟩, ⟨258, true, (447441/1000000)⟩, ⟨125, true, (201049/500000)⟩, ⟨568, true, (92411/500000)⟩, ⟨15, true, (108859/1000000)⟩, ⟨179, true, (95207/1000000)⟩, ⟨237, false, (24337/40000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨159, false, (5983173/13805000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨258, false, (52706729033/63001000000)⟩, ⟨125, false, (52743206361/63001000000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 16, 17, 18, 22, 23, 24, 25, 26, 30, 38, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 30, [60, 5, 50], ⟨237, true, (18987/62500)⟩⟩, ⟨.polynomial 31, [59, 57, 11], ⟨248, true, (321223/1000000)⟩⟩, ⟨.polynomial 32, [53, 52, 14], ⟨137, true, (332751/1000000)⟩⟩, ⟨.polynomial 33, [58, 19, 56, 55, 27], ⟨358, true, (70037/500000)⟩⟩, ⟨.polynomial 45, [22, 50, 21, 52, 30], ⟨245, true, (96643/500000)⟩⟩, ⟨.polynomial 35, [72, 57, 25, 20, 37], ⟨13, true, (11367/100000)⟩⟩, ⟨.polynomial 36, [21, 17, 57, 8, 66, 26, 43], ⟨126, true, (42511/250000)⟩⟩, ⟨.polynomial 9, [22, 71, 4, 9, 6, 27, 44], ⟨127, true, (54121/250000)⟩⟩]
def state35 : List Endpoint := [⟨127, true, (54121/250000)⟩, ⟨126, true, (42511/250000)⟩, ⟨13, true, (11367/100000)⟩, ⟨245, true, (96643/500000)⟩, ⟨358, true, (70037/500000)⟩, ⟨137, true, (332751/1000000)⟩, ⟨248, true, (321223/1000000)⟩, ⟨237, true, (18987/62500)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 37, [3, 70, 54, 17, 6, 19, 39], ⟨46, true, (21897/125000)⟩⟩, ⟨.polynomial 39, [4, 60, 22, 24, 67, 61, 33], ⟨256, true, (169689/1000000)⟩⟩, ⟨.polynomial 40, [76, 55, 30, 24, 4, 57, 40], ⟨47, true, (107691/1000000)⟩⟩, ⟨.polynomial 41, [57, 8, 7, 56, 64, 54, 34], ⟨178, true, (85983/500000)⟩⟩, ⟨.polynomial 15, [64, 74, 32, 61, 6, 31, 49], ⟨168, true, (27289/250000)⟩⟩, ⟨.polynomial 42, [68, 0, 61, 62, 65, 23, 37], ⟨568, true, (46211/250000)⟩⟩, ⟨.polynomial 43, [79, 5, 21], ⟨34, true, (14539/40000)⟩⟩, ⟨.polynomial 17, [4, 79, 62], ⟨45, true, (293691/1000000)⟩⟩]
def state36 : List Endpoint := [⟨45, true, (293691/1000000)⟩, ⟨34, true, (14539/40000)⟩, ⟨568, true, (46211/250000)⟩, ⟨168, true, (27289/250000)⟩, ⟨178, true, (85983/500000)⟩, ⟨47, true, (107691/1000000)⟩, ⟨256, true, (169689/1000000)⟩, ⟨46, true, (21897/125000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 18, [76, 6, 22], ⟨235, true, (79183/200000)⟩⟩, ⟨.polynomial 19, [74, 9, 60], ⟨125, true, (100621/250000)⟩⟩, ⟨.polynomial 44, [8, 74, 4], ⟨258, true, (447533/1000000)⟩⟩, ⟨.polynomial 21, [70, 68, 6], ⟨138, true, (73789/250000)⟩⟩, ⟨.polynomial 22, [20], ⟨123, true, (281299/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [60, 78, 85, 29, 6, 21, 76], ⟨347, true, (177117/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [61, 79, 86, 30, 88, 5], ⟨357, true, (146901/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [62, 80, 87, 31, 17, 2, 53], ⟨137, false, (586987/1000000)⟩⟩]
def state37 : List Endpoint := [⟨137, false, (586987/1000000)⟩, ⟨357, true, (146901/1000000)⟩, ⟨347, true, (177117/1000000)⟩, ⟨123, true, (281299/1000000)⟩, ⟨138, true, (73789/250000)⟩, ⟨258, true, (447533/1000000)⟩, ⟨125, true, (100621/250000)⟩, ⟨235, true, (79183/200000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [63, 81, 88, 32, 27, 22, 70], ⟨478, true, (28209/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [63, 81, 87, 34, 9, 20, 71], ⟨456, true, (14163/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [62, 75, 88, 91, 30, 23, 14], ⟨167, true, (146761/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [61, 34, 85, 87, 29, 93, 11], ⟨56, true, (45541/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [62, 35, 86, 88, 36, 29, 17], ⟨67, true, (30947/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [63, 36, 87, 89, 11, 81, 77], ⟨156, true, (88827/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [64, 37, 88, 90, 87, 7, 77], ⟨567, true, (20119/200000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [53, 81, 36, 91, 29, 84, 6], ⟨468, true, (33807/250000)⟩⟩]
def state38 : List Endpoint := [⟨468, true, (33807/250000)⟩, ⟨567, true, (20119/200000)⟩, ⟨156, true, (88827/250000)⟩, ⟨67, true, (30947/200000)⟩, ⟨56, true, (45541/125000)⟩, ⟨167, true, (146761/1000000)⟩, ⟨456, true, (14163/100000)⟩, ⟨478, true, (28209/200000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [62, 2, 83, 38, 100, 34, 99], ⟨26, true, (499/4000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [63, 76, 30, 10, 101, 35, 100], ⟨27, true, (103301/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [10, 7, 84, 85, 88, 12], ⟨346, true, (11913/125000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [11, 8, 85, 86, 87, 12], ⟨356, true, (133229/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,6, false⟩, [63, 79, 81, 83, 94, 26, 29], ⟨267, true, (117839/1000000)⟩⟩, ⟨.polynomial 26, [35, 75], ⟨48, true, (11063/50000)⟩⟩, ⟨.polynomial 27, [4, 102, 95], ⟨25, true, (196301/500000)⟩⟩, ⟨.polynomial 46, [104, 10, 89], ⟨37, true, (68147/200000)⟩⟩]
def state39 : List Endpoint := [⟨37, true, (68147/200000)⟩, ⟨25, true, (196301/500000)⟩, ⟨48, true, (11063/50000)⟩, ⟨267, true, (117839/1000000)⟩, ⟨356, true, (133229/1000000)⟩, ⟨346, true, (11913/125000)⟩, ⟨27, true, (103301/500000)⟩, ⟨26, true, (499/4000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨37, true, (68147/200000)⟩, ⟨25, true, (196301/500000)⟩, ⟨48, true, (11063/50000)⟩, ⟨267, true, (117839/1000000)⟩, ⟨356, true, (133229/1000000)⟩, ⟨346, true, (11913/125000)⟩, ⟨27, true, (103301/500000)⟩, ⟨26, true, (499/4000)⟩, ⟨468, true, (33807/250000)⟩, ⟨567, true, (20119/200000)⟩, ⟨56, true, (45541/125000)⟩, ⟨167, true, (146761/1000000)⟩, ⟨456, true, (14163/100000)⟩, ⟨347, true, (177117/1000000)⟩, ⟨123, true, (281299/1000000)⟩, ⟨138, true, (73789/250000)⟩, ⟨258, true, (447533/1000000)⟩, ⟨125, true, (100621/250000)⟩, ⟨568, true, (46211/250000)⟩, ⟨17, true, (48173/500000)⟩, ⟨15, true, (108859/1000000)⟩, ⟨179, true, (95207/1000000)⟩, ⟨237, false, (24337/40000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨159, false, (5983173/13805000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨258, false, (52706729033/63001000000)⟩, ⟨125, false, (52743206361/63001000000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 18, 19, 20, 21, 22, 26, 44, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 29, [60, 58, 5], ⟨234, true, (35163/125000)⟩⟩, ⟨.polynomial 30, [61, 4, 51], ⟨237, true, (303839/1000000)⟩⟩, ⟨.polynomial 31, [60, 58, 10], ⟨248, true, (80307/250000)⟩⟩, ⟨.polynomial 32, [54, 53, 14], ⟨137, true, (332761/1000000)⟩⟩, ⟨.polynomial 47, [13, 45, 44], ⟨569, true, (57319/200000)⟩⟩, ⟨.polynomial 33, [60, 20, 58, 57, 29], ⟨358, true, (140077/1000000)⟩⟩, ⟨.polynomial 45, [23, 52, 22, 54, 32], ⟨245, true, (193359/1000000)⟩⟩, ⟨.polynomial 35, [74, 59, 27, 21, 39], ⟨13, true, (113671/1000000)⟩⟩]
def state40 : List Endpoint := [⟨13, true, (113671/1000000)⟩, ⟨245, true, (193359/1000000)⟩, ⟨358, true, (140077/1000000)⟩, ⟨569, true, (57319/200000)⟩, ⟨137, true, (332761/1000000)⟩, ⟨248, true, (80307/250000)⟩, ⟨237, true, (303839/1000000)⟩, ⟨234, true, (35163/125000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 8, [0, 50, 71, 60, 36], ⟨15, true, (5443/50000)⟩⟩, ⟨.polynomial 36, [23, 19, 60, 10, 69, 0, 46], ⟨126, true, (170133/1000000)⟩⟩, ⟨.polynomial 9, [24, 74, 6, 11, 8, 1, 47], ⟨127, true, (43327/200000)⟩⟩, ⟨.polynomial 37, [4, 73, 57, 18, 8, 21, 42], ⟨46, true, (43813/250000)⟩⟩, ⟨.polynomial 39, [5, 63, 24, 26, 70, 64, 36], ⟨256, true, (33943/200000)⟩⟩, ⟨.polynomial 40, [79, 58, 4, 26, 5, 60, 43], ⟨47, true, (21539/200000)⟩⟩, ⟨.polynomial 41, [60, 10, 8, 59, 67, 57, 37], ⟨178, true, (17197/100000)⟩⟩, ⟨.polynomial 15, [67, 77, 6, 64, 7, 33, 52], ⟨168, true, (109159/1000000)⟩⟩]
def state41 : List Endpoint := [⟨168, true, (109159/1000000)⟩, ⟨178, true, (17197/100000)⟩, ⟨47, true, (21539/200000)⟩, ⟨256, true, (33943/200000)⟩, ⟨46, true, (43813/250000)⟩, ⟨127, true, (43327/200000)⟩, ⟨126, true, (170133/1000000)⟩, ⟨15, true, (5443/50000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 42, [71, 0, 64, 65, 68, 24, 40], ⟨568, true, (3697/20000)⟩⟩, ⟨.polynomial 43, [82, 5, 22], ⟨34, true, (90889/250000)⟩⟩, ⟨.polynomial 17, [4, 82, 65], ⟨45, true, (58739/200000)⟩⟩, ⟨.polynomial 18, [79, 6, 23], ⟨235, true, (49493/125000)⟩⟩, ⟨.polynomial 19, [77, 9, 63], ⟨125, true, (80527/200000)⟩⟩, ⟨.polynomial 44, [8, 77, 4], ⟨258, true, (89513/200000)⟩⟩, ⟨.polynomial 22, [21], ⟨123, true, (35163/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [62, 80, 87, 29, 5, 22, 78], ⟨347, true, (22141/125000)⟩⟩]
def state42 : List Endpoint := [⟨347, true, (22141/125000)⟩, ⟨123, true, (35163/125000)⟩, ⟨258, true, (89513/200000)⟩, ⟨125, true, (80527/200000)⟩, ⟨235, true, (49493/125000)⟩, ⟨45, true, (58739/200000)⟩, ⟨34, true, (90889/250000)⟩, ⟨568, true, (3697/20000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [63, 81, 88, 30, 90, 4], ⟨357, true, (29381/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [64, 82, 89, 31, 17, 2, 55], ⟨137, false, (293493/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [65, 83, 90, 32, 28, 23, 72], ⟨478, true, (17631/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [65, 83, 89, 34, 8, 20, 73], ⟨456, true, (70821/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [64, 77, 90, 93, 47, 24, 13], ⟨167, true, (146763/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [63, 34, 87, 89, 30, 95, 10], ⟨56, true, (11387/31250)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [64, 35, 88, 90, 36, 30, 16], ⟨67, true, (30963/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [65, 36, 89, 91, 10, 83, 79], ⟨156, true, (355331/1000000)⟩⟩]
def state43 : List Endpoint := [⟨156, true, (355331/1000000)⟩, ⟨67, true, (30963/200000)⟩, ⟨56, true, (11387/31250)⟩, ⟨167, true, (146763/1000000)⟩, ⟨456, true, (70821/500000)⟩, ⟨478, true, (17631/125000)⟩, ⟨137, false, (293493/500000)⟩, ⟨357, true, (29381/200000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [65, 36, 19, 92, 99, 24, 23], ⟨16, true, (99617/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [55, 83, 36, 93, 30, 86, 6], ⟨468, true, (135229/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [64, 2, 85, 38, 102, 35, 101], ⟨26, true, (124789/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,9, true⟩, [65, 3, 86, 39, 64, 60], ⟨569, false, (156129/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [66, 79, 32, 11, 104, 37, 103], ⟨27, true, (206743/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [11, 8, 87, 88, 91, 13], ⟨346, true, (47653/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [12, 9, 88, 89, 90, 13], ⟨356, true, (13323/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,6, false⟩, [66, 82, 84, 86, 97, 26, 29], ⟨267, true, (58929/500000)⟩⟩]
def state44 : List Endpoint := [⟨267, true, (58929/500000)⟩, ⟨356, true, (13323/100000)⟩, ⟨346, true, (47653/500000)⟩, ⟨27, true, (206743/1000000)⟩, ⟨569, false, (156129/250000)⟩, ⟨26, true, (124789/1000000)⟩, ⟨468, true, (135229/1000000)⟩, ⟨16, true, (99617/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨267, true, (58929/500000)⟩, ⟨356, true, (13323/100000)⟩, ⟨346, true, (47653/500000)⟩, ⟨27, true, (206743/1000000)⟩, ⟨569, false, (156129/250000)⟩, ⟨26, true, (124789/1000000)⟩, ⟨468, true, (135229/1000000)⟩, ⟨16, true, (99617/1000000)⟩, ⟨67, true, (30963/200000)⟩, ⟨56, true, (11387/31250)⟩, ⟨167, true, (146763/1000000)⟩, ⟨456, true, (70821/500000)⟩, ⟨137, false, (293493/500000)⟩, ⟨347, true, (22141/125000)⟩, ⟨123, true, (35163/125000)⟩, ⟨258, true, (89513/200000)⟩, ⟨125, true, (80527/200000)⟩, ⟨568, true, (3697/20000)⟩, ⟨178, true, (17197/100000)⟩, ⟨15, true, (5443/50000)⟩, ⟨569, true, (57319/200000)⟩, ⟨248, true, (80307/250000)⟩, ⟨567, true, (20119/200000)⟩, ⟨179, true, (95207/1000000)⟩, ⟨237, false, (24337/40000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨135, false, (220/251)⟩, ⟨258, false, (52706729033/63001000000)⟩, ⟨125, false, (52743206361/63001000000)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 14, 16, 17, 18, 19, 23, 25, 31, 35, 37, 49, 61, 62, 63, 64, 66, 67, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [4, 38, 39, 22, 19, 7, 61], ⟨17, true, (96347/1000000)⟩⟩, ⟨.polynomial 26, [22, 37], ⟨48, true, (13829/62500)⟩⟩, ⟨.polynomial 27, [5, 64, 57], ⟨25, true, (392743/1000000)⟩⟩, ⟨.polynomial 46, [66, 11, 51], ⟨37, true, (68163/200000)⟩⟩, ⟨.polynomial 29, [62, 60, 6], ⟨234, true, (140653/500000)⟩⟩, ⟨.polynomial 30, [63, 5, 53], ⟨237, true, (151929/500000)⟩⟩, ⟨.polynomial 31, [62, 60, 12], ⟨248, true, (321229/1000000)⟩⟩, ⟨.polynomial 48, [36, 8, 56], ⟨156, false, (130053/200000)⟩⟩]
def state45 : List Endpoint := [⟨156, false, (130053/200000)⟩, ⟨248, true, (321229/1000000)⟩, ⟨237, true, (151929/500000)⟩, ⟨234, true, (140653/500000)⟩, ⟨37, true, (68163/200000)⟩, ⟨25, true, (392743/1000000)⟩, ⟨48, true, (13829/62500)⟩, ⟨17, true, (96347/1000000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 32, [57, 56, 18], ⟨137, true, (332763/1000000)⟩⟩, ⟨.polynomial 45, [25, 53, 24, 55, 36], ⟨245, true, (193387/1000000)⟩⟩, ⟨.polynomial 35, [75, 60, 29, 24, 41], ⟨13, true, (14209/125000)⟩⟩, ⟨.polynomial 8, [0, 51, 72, 61, 44], ⟨139, true, (11381/100000)⟩⟩, ⟨.polynomial 36, [26, 21, 61, 9, 70, 31, 47], ⟨126, true, (21271/125000)⟩⟩, ⟨.polynomial 9, [27, 75, 4, 10, 7, 32, 48], ⟨127, true, (54173/250000)⟩⟩, ⟨.polynomial 37, [4, 74, 58, 19, 7, 23, 44], ⟨46, true, (175281/1000000)⟩⟩, ⟨.polynomial 39, [5, 64, 26, 29, 71, 65, 41], ⟨256, true, (42431/250000)⟩⟩]
def state46 : List Endpoint := [⟨256, true, (42431/250000)⟩, ⟨46, true, (175281/1000000)⟩, ⟨127, true, (54173/250000)⟩, ⟨126, true, (21271/125000)⟩, ⟨139, true, (11381/100000)⟩, ⟨13, true, (14209/125000)⟩, ⟨245, true, (193387/1000000)⟩, ⟨137, true, (332763/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 40, [80, 59, 35, 29, 5, 61, 45], ⟨47, true, (6731/62500)⟩⟩, ⟨.polynomial 15, [67, 77, 36, 64, 6, 34, 52], ⟨168, true, (2729/25000)⟩⟩, ⟨.polynomial 42, [71, 0, 64, 65, 68, 24, 44], ⟨568, true, (184851/1000000)⟩⟩, ⟨.polynomial 49, [35, 57, 6, 58, 3, 42, 11], ⟨279, true, (106771/1000000)⟩⟩, ⟨.polynomial 43, [83, 5, 22], ⟨34, true, (363587/1000000)⟩⟩, ⟨.polynomial 17, [4, 83, 66], ⟨45, true, (4589/15625)⟩⟩, ⟨.polynomial 18, [80, 6, 23], ⟨235, true, (197977/500000)⟩⟩, ⟨.polynomial 19, [78, 9, 64], ⟨125, true, (100673/250000)⟩⟩]
def state47 : List Endpoint := [⟨125, true, (100673/250000)⟩, ⟨235, true, (197977/500000)⟩, ⟨45, true, (4589/15625)⟩, ⟨34, true, (363587/1000000)⟩, ⟨279, true, (106771/1000000)⟩, ⟨568, true, (184851/1000000)⟩, ⟨168, true, (2729/25000)⟩, ⟨47, true, (6731/62500)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 44, [8, 78, 5], ⟨258, true, (17903/40000)⟩⟩, ⟨.polynomial 50, [80, 5, 64], ⟨259, true, (292771/1000000)⟩⟩, ⟨.polynomial 22, [21], ⟨123, true, (140653/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [64, 82, 89, 30, 6, 22, 80], ⟨347, true, (177133/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [65, 83, 90, 31, 92, 5], ⟨357, true, (73453/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [66, 84, 91, 32, 27, 22, 73], ⟨478, true, (141049/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [66, 84, 90, 35, 8, 20, 74], ⟨456, true, (141647/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [66, 2, 93, 27, 92, 19, 71], ⟨179, true, (11901/125000)⟩⟩]
def state48 : List Endpoint := [⟨179, true, (11901/125000)⟩, ⟨456, true, (141647/1000000)⟩, ⟨478, true, (141049/1000000)⟩, ⟨357, true, (73453/500000)⟩, ⟨347, true, (177133/1000000)⟩, ⟨123, true, (140653/500000)⟩, ⟨259, true, (292771/1000000)⟩, ⟨258, true, (17903/40000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨179, true, (11901/125000)⟩, ⟨456, true, (141647/1000000)⟩, ⟨478, true, (141049/1000000)⟩, ⟨357, true, (73453/500000)⟩, ⟨347, true, (177133/1000000)⟩, ⟨123, true, (140653/500000)⟩, ⟨259, true, (292771/1000000)⟩, ⟨258, true, (17903/40000)⟩, ⟨125, true, (100673/250000)⟩, ⟨45, true, (4589/15625)⟩, ⟨139, true, (11381/100000)⟩, ⟨137, true, (332763/1000000)⟩, ⟨156, false, (130053/200000)⟩, ⟨248, true, (321229/1000000)⟩, ⟨25, true, (392743/1000000)⟩, ⟨17, true, (96347/1000000)⟩, ⟨267, true, (58929/500000)⟩, ⟨356, true, (13323/100000)⟩, ⟨346, true, (47653/500000)⟩, ⟨137, false, (293493/500000)⟩, ⟨178, true, (17197/100000)⟩, ⟨15, true, (5443/50000)⟩, ⟨569, true, (57319/200000)⟩, ⟨237, false, (24337/40000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨135, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 20, 23, 24, 25, 29, 31, 32, 33, 34, 44, 50, 51, 52, 56, 57, 58, 59, 60, 61, 64, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [30, 42, 54, 57, 15, 11, 20], ⟨167, true, (36691/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [30, 19, 51, 53, 15, 59, 10], ⟨56, true, (182203/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [31, 20, 52, 54, 10, 47, 43], ⟨156, true, (355339/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [26, 46, 19, 55, 16, 49, 5], ⟨468, true, (13523/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [32, 1, 48, 21, 64, 18, 63], ⟨26, true, (31201/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [33, 41, 16, 8, 65, 19, 64], ⟨27, true, (103399/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [25, 5, 49, 50, 53, 10], ⟨346, true, (95307/1000000)⟩⟩, ⟨.polynomial 27, [1, 63, 56], ⟨25, true, (196399/500000)⟩⟩]
def state49 : List Endpoint := [⟨25, true, (196399/500000)⟩, ⟨346, true, (95307/1000000)⟩, ⟨27, true, (103399/500000)⟩, ⟨26, true, (31201/250000)⟩, ⟨468, true, (13523/100000)⟩, ⟨156, true, (355339/1000000)⟩, ⟨56, true, (182203/500000)⟩, ⟨167, true, (36691/250000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 28, [3, 62, 56], ⟨28, true, (77701/250000)⟩⟩, ⟨.polynomial 29, [61, 59, 2], ⟨234, true, (281307/1000000)⟩⟩, ⟨.polynomial 31, [60, 58, 6], ⟨248, true, (32123/100000)⟩⟩, ⟨.polynomial 45, [19, 50, 18, 52, 37], ⟨245, true, (48349/250000)⟩⟩, ⟨.polynomial 36, [17, 10, 56, 4, 64, 33, 43], ⟨126, true, (85091/500000)⟩⟩, ⟨.polynomial 39, [1, 57, 14, 18, 63, 58, 38], ⟨256, true, (2652/15625)⟩⟩, ⟨.polynomial 51, [0, 24, 36, 19, 20, 58, 42], ⟨269, true, (36271/250000)⟩⟩, ⟨.polynomial 49, [23, 48, 2, 49, 1, 15, 27], ⟨279, true, (53391/500000)⟩⟩]
def state50 : List Endpoint := [⟨279, true, (53391/500000)⟩, ⟨269, true, (36271/250000)⟩, ⟨256, true, (2652/15625)⟩, ⟨126, true, (85091/500000)⟩, ⟨245, true, (48349/250000)⟩, ⟨248, true, (32123/100000)⟩, ⟨234, true, (281307/1000000)⟩, ⟨28, true, (77701/250000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨279, true, (53391/500000)⟩, ⟨269, true, (36271/250000)⟩, ⟨256, true, (2652/15625)⟩, ⟨126, true, (85091/500000)⟩, ⟨248, true, (32123/100000)⟩, ⟨234, true, (281307/1000000)⟩, ⟨28, true, (77701/250000)⟩, ⟨346, true, (95307/1000000)⟩, ⟨27, true, (103399/500000)⟩, ⟨356, true, (13323/100000)⟩, ⟨569, true, (57319/200000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (31657/55000)⟩, ⟨234, false, (41580/63001)⟩, ⟨25, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 5, 6, 7, 9, 10, 33, 38, 40, 43, 45, 48, 51, 52, 53, 54, 56, 62, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.polynomial 18, [24, 2, 9], ⟨235, true, (197979/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [15, 22, 29, 9, 30, 0], ⟨357, true, (146907/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [15, 9, 24, 26, 23, 0, 21], ⟨567, true, (25149/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,6, false⟩, [15, 19, 21, 22, 25, 5, 6], ⟨267, true, (29467/250000)⟩⟩]
def state51 : List Endpoint := [⟨267, true, (29467/250000)⟩, ⟨567, true, (25149/250000)⟩, ⟨357, true, (146907/1000000)⟩, ⟨235, true, (197979/500000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-281307/1000000),[])]
def factor1 : Polynomial := [(1,[2]), (-1,[1]), ((-197979/500000),[])]
def factor2 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-32123/100000),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor4 : Polynomial := [((-347/500),[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])]
def factor5 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-57319/200000),[])]
def factor6 : Polynomial := [(1,[6, 9]), (-1,[1, 9]), (-1,[7, 8]), (1,[1, 7]), ((-29467/250000),[])]
def factor7 : Polynomial := [(-1,[6, 9]), (1,[6]), (1,[4, 9]), (1,[7, 8]), (-1,[4, 7]), (-1,[8]), ((-25149/250000),[])]
def factor8 : Polynomial := [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2]), ((-13323/100000),[])]
def factor9 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-146907/1000000),[])]
def factor10 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-36271/250000),[])]
def factor11 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-53391/500000),[])]
def factor12 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[8, 13]), (-1,[0, 8]), (-1,[9, 12]), (1,[0, 12]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[5]),(-1,[3])]
namespace CoordinateRelation17
def rel : Relation := Relation.quad (2,3,8,4) [6] false
end CoordinateRelation17
def factor17 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]
namespace CoordinateRelation18
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
end CoordinateRelation18
def factor18 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), (-1,[2, 3]), (1,[1, 3])]
def factor19 : Polynomial := [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10]), ((-77701/250000),[])]
def factor20 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor26 : Polynomial := [(-1,[4, 9]), (1,[0, 4]), (1,[8]), (-1,[0, 8]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[2]),(-1,[4])]
def factor28 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[4]),(-1,[4,0]),(-93/250,[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state51, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨234, true, (281307/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((281307/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (197979/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((197979/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (32123/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((32123/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨345, false, (153/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,5)) ≤ (((153/500):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (57319/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((57319/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨267, true, (29467/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) true hs (by decide) (by decide +kernel)
    change (((29467/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨567, true, (25149/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) false hs (by decide) (by decide +kernel)
    change (((25149/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, true, (13323/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)
    change (((13323/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (146907/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((146907/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (36271/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((36271/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (53391/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((53391/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨79, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (2,3,8,4) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation17.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation17.rel.index facts true).getD [] = (CoordinateRelation17.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation17.rel.terms) hs (by decide +kernel) hr
    unfold factor17
    norm_num [CoordinateRelation17.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation18.terms (by simpa [CoordinateRelation18.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation18.terms) hs (by decide +kernel) hr
    unfold factor18
    norm_num [CoordinateRelation18.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨28, true, (77701/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)
    change (((77701/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,8)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.simple_cap_costs.2
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]

def terminalBox : Box := [((8421/62500),(35971/62500)), ((31357/250000),(235033/500000)), ((266391/500000),(219097/250000)), ((530897/1000000),(876161/1000000)), ((266391/500000),(219097/250000)), ((530897/1000000),(876161/1000000)), ((355181/1000000),(743163/1000000)), ((123841/1000000),(91777/200000)), ((279687/1000000),(72949/100000)), ((311903/500000),(220/251)), ((352141/500000),1), ((123839/1000000),(508893/1000000)), ((31357/250000),(109859/200000)), ((88009/125000),1)]

def box0 : Box := [((31/251),(31657/55000)), ((31/251),(480537/1000000)), ((519463/1000000),(220/251)), ((49/100),(220/251)), ((504057/1000000),(220/251)), ((23343/55000),(220/251)), ((14519/62500),(752987/1000000)), ((31/251),(515841/1000000)), ((35657/250000),(75299/100000)), ((258709/500000),(220/251)), ((693279/1000000),1), ((31/251),(51/100)), ((31/251),(137379/250000)), ((611627/1000000),1)]
def cutGroup0 : List Cut := [⟨0,1,false,(555549/1000000)⟩, ⟨1,1,false,(480537/1000000)⟩, ⟨1,2,true,(519463/1000000)⟩, ⟨2,3,true,(49/100)⟩, ⟨2,11,false,(51/100)⟩, ⟨3,10,true,(693279/1000000)⟩, ⟨4,4,true,(504057/1000000)⟩, ⟨5,12,false,(137379/250000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmmmp.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(31657/55000)), ((31/251),(480537/1000000)), ((519463/1000000),(220/251)), ((49/100),(220/251)), ((504057/1000000),(220/251)), ((23343/55000),(220/251)), ((268589/1000000),(148653/200000)), ((31/251),(58121/125000)), ((143479/1000000),(182397/250000)), ((526827/1000000),(220/251)), ((693279/1000000),1), ((31/251),(51/100)), ((31/251),(137379/250000)), ((611627/1000000),1)]
def cutGroup1 : List Cut := [⟨6,6,true,(260677/1000000)⟩, ⟨7,8,false,(2326/3125)⟩, ⟨8,6,false,(148653/200000)⟩, ⟨9,8,false,(182397/250000)⟩, ⟨10,6,true,(268589/1000000)⟩, ⟨11,8,true,(143479/1000000)⟩, ⟨12,9,true,(526827/1000000)⟩, ⟨13,7,false,(58121/125000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((5357/40000),(31657/55000)), ((3131/25000),(470329/1000000)), ((519463/1000000),(220/251)), ((529671/1000000),(220/251)), ((504057/1000000),(220/251)), ((529671/1000000),(220/251)), ((88279/250000),(148653/200000)), ((31/251),(58121/125000)), ((77999/500000),(182397/250000)), ((526827/1000000),(220/251)), ((693279/1000000),1), ((31/251),(51/100)), ((31/251),(137379/250000)), ((611627/1000000),1)]
def cutGroup2 : List Cut := [⟨14,6,true,(88279/250000)⟩, ⟨15,8,true,(77999/500000)⟩, ⟨16,5,true,(49/100)⟩, ⟨17,1,false,(470329/1000000)⟩, ⟨17,3,true,(529671/1000000)⟩, ⟨18,5,true,(529671/1000000)⟩, ⟨19,0,true,(5357/40000)⟩, ⟨20,1,true,(3131/25000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((5357/40000),(31657/55000)), ((3131/25000),(470329/1000000)), ((260599/500000),(175289/200000)), ((529671/1000000),(220/251)), ((106399/200000),(220/251)), ((529671/1000000),(220/251)), ((88279/250000),(148653/200000)), ((31/251),(58121/125000)), ((77999/500000),(182397/250000)), ((526827/1000000),(220/251)), ((347463/500000),1), ((123793/1000000),(254637/500000)), ((3131/25000),(137379/250000)), ((622671/1000000),1)]
def cutGroup3 : List Cut := [⟨21,12,true,(3131/25000)⟩, ⟨22,11,true,(123793/1000000)⟩, ⟨1,2,true,(260599/500000)⟩, ⟨2,11,false,(254637/500000)⟩, ⟨3,2,false,(175289/200000)⟩, ⟨3,10,true,(347463/500000)⟩, ⟨4,4,true,(106399/200000)⟩, ⟨23,13,true,(622671/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((5357/40000),(31657/55000)), ((3131/25000),(470329/1000000)), ((260599/500000),(175289/200000)), ((529671/1000000),(220/251)), ((106399/200000),(220/251)), ((529671/1000000),(876207/1000000)), ((88279/250000),(371619/500000)), ((123801/1000000),(58121/125000)), ((69537/250000),(182397/250000)), ((622671/1000000),(220/251)), ((347463/500000),1), ((123793/1000000),(254637/500000)), ((3131/25000),(274703/500000)), ((702979/1000000),1)]
def cutGroup4 : List Cut := [⟨24,5,false,(876207/1000000)⟩, ⟨24,13,true,(702979/1000000)⟩, ⟨25,7,true,(123801/1000000)⟩, ⟨5,12,false,(274703/500000)⟩, ⟨8,6,false,(371619/500000)⟩, ⟨11,8,true,(191961/1000000)⟩, ⟨12,9,true,(622671/1000000)⟩, ⟨26,8,true,(69537/250000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((5357/40000),(31657/55000)), ((3131/25000),(470329/1000000)), ((106399/200000),(438199/500000)), ((529671/1000000),(27381/31250)), ((106399/200000),(438199/500000)), ((529671/1000000),(876207/1000000)), ((3549/10000),(371619/500000)), ((123801/1000000),(14349/31250)), ((69537/250000),(182397/250000)), ((622671/1000000),(220/251)), ((347463/500000),1), ((123793/1000000),(254637/500000)), ((3131/25000),(274703/500000)), ((702979/1000000),1)]
def cutGroup5 : List Cut := [⟨13,7,false,(14349/31250)⟩, ⟨14,6,true,(3549/10000)⟩, ⟨16,3,false,(876207/1000000)⟩, ⟨27,2,true,(106399/200000)⟩, ⟨27,4,false,(175289/200000)⟩, ⟨28,2,false,(438199/500000)⟩, ⟨29,4,false,(438199/500000)⟩, ⟨30,3,false,(27381/31250)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((8421/62500),(35971/62500)), ((125291/1000000),(470093/1000000)), ((106399/200000),(438199/500000)), ((265403/500000),(27381/31250)), ((106399/200000),(438199/500000)), ((265403/500000),(27381/31250)), ((3549/10000),(371619/500000)), ((123801/1000000),(14349/31250)), ((69537/250000),(182397/250000)), ((622671/1000000),(220/251)), ((347463/500000),1), ((123793/1000000),(254637/500000)), ((125291/1000000),(274703/500000)), ((702979/1000000),1)]
def cutGroup6 : List Cut := [⟨31,5,false,(27381/31250)⟩, ⟨32,12,true,(125291/1000000)⟩, ⟨33,1,true,(125291/1000000)⟩, ⟨34,0,false,(35971/62500)⟩, ⟨17,1,false,(470093/1000000)⟩, ⟨17,3,true,(265403/500000)⟩, ⟨18,5,true,(265403/500000)⟩, ⟨19,0,true,(8421/62500)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((8421/62500),(35971/62500)), ((31357/250000),(470093/1000000)), ((106399/200000),(219097/250000)), ((265403/500000),(27381/31250)), ((266391/500000),(438199/500000)), ((265403/500000),(876161/1000000)), ((3549/10000),(371619/500000)), ((123801/1000000),(14349/31250)), ((69537/250000),(182397/250000)), ((622671/1000000),(220/251)), ((352141/500000),1), ((123839/1000000),(508893/1000000)), ((31357/250000),(274703/500000)), ((702979/1000000),1)]
def cutGroup7 : List Cut := [⟨20,1,true,(31357/250000)⟩, ⟨21,12,true,(31357/250000)⟩, ⟨22,11,true,(123839/1000000)⟩, ⟨2,11,false,(508893/1000000)⟩, ⟨3,2,false,(219097/250000)⟩, ⟨3,10,true,(352141/500000)⟩, ⟨4,4,true,(266391/500000)⟩, ⟨24,5,false,(876161/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((8421/62500),(35971/62500)), ((31357/250000),(470093/1000000)), ((106399/200000),(219097/250000)), ((265403/500000),(27381/31250)), ((266391/500000),(438199/500000)), ((265403/500000),(876161/1000000)), ((3549/10000),(743163/1000000)), ((123841/1000000),(91777/200000)), ((279687/1000000),(72949/100000)), ((311903/500000),(220/251)), ((352141/500000),1), ((123839/1000000),(508893/1000000)), ((31357/250000),(109859/200000)), ((88009/125000),1)]
def cutGroup8 : List Cut := [⟨24,13,true,(88009/125000)⟩, ⟨25,7,true,(123841/1000000)⟩, ⟨5,12,false,(109859/200000)⟩, ⟨8,6,false,(743163/1000000)⟩, ⟨9,8,false,(72949/100000)⟩, ⟨12,9,true,(311903/500000)⟩, ⟨26,8,true,(279687/1000000)⟩, ⟨13,7,false,(91777/200000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def cutGroup9 : List Cut := [⟨14,6,true,(355181/1000000)⟩, ⟨16,3,false,(876161/1000000)⟩, ⟨27,2,true,(266391/500000)⟩, ⟨27,4,false,(219097/250000)⟩, ⟨17,1,false,(235033/500000)⟩, ⟨17,3,true,(530897/1000000)⟩, ⟨18,5,true,(530897/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state51, e.Holds (areaVars W)) :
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
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmmmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFQ hBPR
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
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hkept27 := retain_endpoints hstate26 retainChecked27
  have hstate27 := replayWithCorners_sound hs hx hr hkept27 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hkept31 := retain_endpoints hstate30 retainChecked31
  have hstate31 := replayWithCorners_sound hs hx hr hkept31 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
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
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hkept45 := retain_endpoints hstate44 retainChecked45
  have hstate45 := replayWithCorners_sound hs hx hr hkept45 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hkept49 := retain_endpoints hstate48 retainChecked49
  have hstate49 := replayWithCorners_sound hs hx hr hkept49 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hkept51 := retain_endpoints hstate50 retainChecked51
  have hstate51 := replayWithCorners_sound hs hx hr hkept51 checked51
  exact coordinate_bounds p hbox hs hstate51


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (7,8,1) false, Bracket.fact (5,6,2) false, Bracket.fact (7,8,5) true, Bracket.fact (6,9,8) false, Bracket.fact (7,0,4) true, Bracket.fact (1,6,8) true, Bracket.fact (6,0,3) true, Bracket.fact (7,0,9) false, Bracket.fact (6,0,4) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,6,8) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,5,7) true :: Bracket.fact (2,6,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,8) false hBPR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-46671831093/250000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-24163904861/1000000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-52634872881/1000000000000))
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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-326153901/20000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,4,7) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((42444312979/1000000000000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-126427336177/1000000000000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-880393029/62500000000))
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
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-15386783187/200000000000))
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
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((91526404841/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (5,6,8) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  let tb17 := (Bracket.fact (5,6,2) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (6,0,4) false) :: tb9
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .central false, .hull 4, .hull 5, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨3, .central false, .hull 3, .hull 5, false, false⟩, ⟨5, .hull 6, .central true, .hull 4, false, true⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩]) ht9 (by rfl)
  let tb18 := (Bracket.fact (7,8,1) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨7, .central true, .hull 4, .hull 5, false, false⟩]) ht17 (by rfl)
  exact ht18

def seeds : List Endpoint := [⟨579, false, (1765666539/6250000000)⟩, ⟨159, false, (4403469861/12500000000)⟩, ⟨158, false, (103230468313/125000000000)⟩, ⟨145, false, (469103/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨137, false, (86615222707997/125500000000000)⟩, ⟨359, false, (9387/12500)⟩, ⟨135, false, (219097/250000)⟩, ⟨129, false, (539483359869/1000000000000)⟩, ⟨128, false, (51880956831/62500000000)⟩, ⟨125, false, (413034744921/500000000000)⟩, ⟨245, false, (329154491731/500000000000)⟩, ⟨235, false, (9387/12500)⟩, ⟨234, false, (8224523307/12500000000)⟩, ⟨45, false, (327098275049/500000000000)⟩, ⟨38, false, (270014904587/500000000000)⟩, ⟨35, false, (219097/250000)⟩, ⟨34, false, (335600057/400000000)⟩, ⟨28, false, (141794275449/250000000000)⟩, ⟨25, false, (69/100)⟩, ⟨23, false, (337659777/781250000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (530897/1000000)⟩, ⟨345, true, (30903/250000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (170845508269/500000000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (530897/1000000)⟩, ⟨245, true, (86965255079/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (172901724951/500000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨27, true, (12378372449/125000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,7,9) false (1765666539/6250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 9 false
              [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12])] ((1765666539/6250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,9) false (4403469861/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 9 false
              [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12])] ((4403469861/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (103230468313/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((103230468313/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (469103/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((469103/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,1,7) false (86615222707997/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 7 false
              [(1,[2, 9]), (1,[5, 8]), (-1,[2, 5])] ((86615222707997/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (9387/12500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((9387/12500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (219097/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((219097/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (539483359869/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((539483359869/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (51880956831/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((51880956831/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (413034744921/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((413034744921/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (329154491731/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((329154491731/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (9387/12500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((9387/12500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (8224523307/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((8224523307/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (327098275049/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((327098275049/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (270014904587/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((270014904587/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (219097/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((219097/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (335600057/400000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((335600057/400000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (141794275449/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((141794275449/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,2,3) true (337659777/781250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 3 true
              [(-1,[0, 1]), (1,[0, 2])] ((337659777/781250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (530897/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-530897/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (30903/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-30903/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (170845508269/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-170845508269/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (530897/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-530897/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (86965255079/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-86965255079/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (172901724951/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-172901724951/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,7) true (12378372449/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 7 false
              [(-1,[1, 9]), (1,[0, 1]), (-1,[0, 8])] ((-12378372449/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,2,8) 6
def clause : Clause := [[(1,[28]), (-1,[26]), (-1,[268]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,0,4,1,8⟩
def clause : Clause := [[(1,[24, 128]), (-1,[12, 248]), (-1,[28, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,5,1,6,7⟩
def clause : Clause := [[(-1,[135, 367]), (1,[356, 137]), (-1,[357, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨4,0,2,5,8⟩
def clause : Clause := [[(-1,[24, 458]), (-1,[45, 248]), (1,[48, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,2,5,1,7⟩
def clause : Clause := [[(-1,[245, 147]), (-1,[124, 457]), (1,[247, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(1,[25, 357]), (-1,[35, 257]), (-1,[57, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,2,4,5,7⟩
def clause : Clause := [[(-1,[124, 157]), (-1,[125, 147]), (1,[127, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 2 4 3 1 6 7
def clause : Clause := [[(-1,[136, 247]), (1,[167, 234]), (-1,[367, 124]), (-1,[137, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 2 6 0 3 4 5
def clause : Clause := [[(1,[34, 256]), (-1,[345, 26]), (-1,[45, 236]), (-1,[35, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 3 5 0 4 1 7
def clause : Clause := [[(-1,[14, 357]), (-1,[147, 35]), (-1,[17, 345]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (-1,[257, 14]), (-1,[57, 124]), (1,[27, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 6 8 0 3 4 5
def clause : Clause := [[(1,[34, 568]), (-1,[345, 68]), (-1,[45, 368]), (-1,[35, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 6 8 0 3 5 1
def clause : Clause := [[(1,[35, 168]), (-1,[135, 68]), (-1,[15, 368]), (-1,[13, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(-1,[136]), (-1,[367]), (1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [[(-1,[136]), (-1,[368]), (1,[138]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.supportPent (0,7,4,6,2) false
def clause : Clause := [(rel.index facts true).getD []]
end C23

namespace C24
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C24

namespace C25
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C25

namespace C26
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C26

namespace C27
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C27

namespace C28
def terms : SignedPoly := earSupportTerms (8,4,5,0,2) true (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C28

namespace C29
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.fan (2,4,8) 6
def clause : Clause := [[(1,[248]), (-1,[246]), (-1,[468]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.fan (3,1,7) 6
def clause : Clause := [[(1,[137]), (-1,[136]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.plucker ⟨4,2,3,1,7⟩
def clause : Clause := [[(-1,[234, 147]), (-1,[124, 347]), (1,[247, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.plucker ⟨4,2,5,1,6⟩
def clause : Clause := [[(1,[245, 146]), (-1,[124, 456]), (-1,[246, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.plucker ⟨5,3,4,1,8⟩
def clause : Clause := [[(1,[345, 158]), (-1,[135, 458]), (-1,[358, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.plucker ⟨1,0,2,3,5⟩
def clause : Clause := [[(-1,[12, 135]), (1,[13, 125]), (-1,[15, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 0 5 2 3 1 6
def clause : Clause := [[(-1,[123, 56]), (-1,[136, 25]), (1,[126, 35]), (-1,[236, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 0 5 2 3 1 7
def clause : Clause := [[(-1,[123, 57]), (-1,[137, 25]), (1,[127, 35]), (-1,[237, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 2 7 3 4 5 1
def clause : Clause := [[(-1,[345, 127]), (-1,[145, 237]), (1,[135, 247]), (-1,[134, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (-1,[456, 123]), (1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 3 1 2 4 6 7
def clause : Clause := [[(-1,[246, 137]), (-1,[467, 123]), (1,[267, 134]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(-1,[35, 147]), (1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 1 7 3 4 5 8
def clause : Clause := [[(1,[345, 178]), (-1,[458, 137]), (-1,[358, 147]), (-1,[348, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.six 6 8 3 4 5 1
def clause : Clause := [[(-1,[345, 168]), (-1,[145, 368]), (-1,[135, 468]), (1,[134, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.plucker ⟨3,2,1,6,7⟩
def clause : Clause := [[(-1,[123, 367]), (1,[236, 137]), (-1,[237, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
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
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,7,4,6,2) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C24.terms (by simpa [C24.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C25.terms (by simpa [C25.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C26.terms (by
      have h := p.upper_area.1
      norm_num [C26.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C27.terms (by
      have h := p.upper_area.2
      norm_num [C27.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 8 4 5 0 2 true (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (8,4,5) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,0) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,0) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,0,2) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,0,2) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [62, 55, 42], ⟨25, true, (142513/500000)⟩⟩, ⟨.polynomial 1, [19, 53, 42], ⟨26, false, (190589/500000)⟩⟩, ⟨.polynomial 2, [67, 58, 66, 61, 21], ⟨13, true, (106073/1000000)⟩⟩, ⟨.polynomial 3, [67, 47, 64, 49, 12], ⟨24, true, (41939/200000)⟩⟩, ⟨.polynomial 4, [40, 36, 39, 38, 9], ⟨356, true, (106049/1000000)⟩⟩, ⟨.polynomial 5, [1, 33, 62, 49, 16], ⟨48, true, (147867/1000000)⟩⟩, ⟨.polynomial 6, [53, 33, 52, 35, 9], ⟨247, true, (34933/250000)⟩⟩, ⟨.polynomial 7, [66, 49, 62, 57, 26], ⟨357, true, (131143/1000000)⟩⟩]
def state0 : List Endpoint := [⟨357, true, (131143/1000000)⟩, ⟨247, true, (34933/250000)⟩, ⟨48, true, (147867/1000000)⟩, ⟨356, true, (106049/1000000)⟩, ⟨24, true, (41939/200000)⟩, ⟨13, true, (106073/1000000)⟩, ⟨26, false, (190589/500000)⟩, ⟨25, true, (142513/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [72, 34, 61, 54, 16], ⟨14, true, (107551/1000000)⟩⟩, ⟨.polynomial 9, [6, 32, 62, 45, 13], ⟨15, true, (21567/200000)⟩⟩, ⟨.polynomial 10, [56, 34, 53, 37, 13], ⟨127, true, (172991/1000000)⟩⟩, ⟨.polynomial 11, [45, 4, 43, 57, 44, 56, 24], ⟨167, true, (5369/40000)⟩⟩, ⟨.polynomial 12, [52, 75, 69, 61, 71, 57, 29], ⟨256, true, (24311/200000)⟩⟩, ⟨.polynomial 13, [4, 5, 40, 72, 67, 53, 20], ⟨47, true, (12857/125000)⟩⟩, ⟨.polynomial 14, [13, 41, 56, 5, 69, 60, 17], ⟨27, true, (183079/1000000)⟩⟩, ⟨.polynomial 15, [55, 67, 72, 46, 74, 40, 32], ⟨568, true, (24311/200000)⟩⟩]
def state1 : List Endpoint := [⟨568, true, (24311/200000)⟩, ⟨27, true, (183079/1000000)⟩, ⟨47, true, (12857/125000)⟩, ⟨256, true, (24311/200000)⟩, ⟨167, true, (5369/40000)⟩, ⟨127, true, (172991/1000000)⟩, ⟨15, true, (21567/200000)⟩, ⟨14, true, (107551/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [52, 68, 6, 47, 13, 0, 32], ⟨168, true, (499/5000)⟩⟩, ⟨.polynomial 17, [2, 72, 59], ⟨25, true, (369079/1000000)⟩⟩, ⟨.polynomial 18, [4, 73, 47], ⟨45, true, (36107/125000)⟩⟩, ⟨.polynomial 19, [68, 6, 14], ⟨235, true, (80151/250000)⟩⟩, ⟨.polynomial 20, [62, 9, 44], ⟨125, true, (358991/1000000)⟩⟩, ⟨.polynomial 21, [55, 53, 9], ⟨137, true, (12809/40000)⟩⟩, ⟨.polynomial 22, [56, 53, 5], ⟨138, true, (1429/5000)⟩⟩, ⟨.polynomial 23, [8, 21], ⟨67, true, (57431/500000)⟩⟩]
def state2 : List Endpoint := [⟨67, true, (57431/500000)⟩, ⟨138, true, (1429/5000)⟩, ⟨137, true, (12809/40000)⟩, ⟨125, true, (358991/1000000)⟩, ⟨235, true, (80151/250000)⟩, ⟨45, true, (36107/125000)⟩, ⟨25, true, (369079/1000000)⟩, ⟨168, true, (499/5000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [75], ⟨123, true, (279/1000)⟩⟩, ⟨.polynomial 25, [15], ⟨13, true, (21567/200000)⟩⟩, ⟨.polynomial 26, [56], ⟨134, false, (721/1000)⟩⟩, ⟨.polynomial 27, [63], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,3, true⟩, [47, 70, 83, 13, 93, 44], ⟨37, false, (62761/100000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 2,3, true⟩, [48, 71, 84, 14, 49, 41], ⟨237, false, (606781/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [49, 72, 85, 15, 90, 81, 70], ⟨347, true, (174503/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [50, 73, 86, 16, 90, 11], ⟨357, true, (547/4000)⟩⟩]
def state3 : List Endpoint := [⟨357, true, (547/4000)⟩, ⟨347, true, (174503/1000000)⟩, ⟨237, false, (606781/1000000)⟩, ⟨37, false, (62761/100000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (21567/200000)⟩, ⟨123, true, (279/1000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [51, 74, 87, 17, 6, 7, 39], ⟨137, false, (294003/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [52, 75, 88, 18, 27, 77, 61], ⟨478, true, (15683/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [52, 75, 86, 97, 15, 81, 62], ⟨456, true, (8649/62500)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,5, false⟩, [6, 67, 11, 93, 94, 3], ⟨356, true, (123101/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [51, 67, 88, 94, 22, 5, 2], ⟨467, true, (119087/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [51, 66, 92, 23, 100, 82, 24], ⟨267, true, (97489/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [51, 76, 83, 87, 20, 97, 19], ⟨56, true, (17873/50000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [52, 77, 84, 88, 18, 75, 69], ⟨156, true, (87241/250000)⟩⟩]
def state4 : List Endpoint := [⟨156, true, (87241/250000)⟩, ⟨56, true, (17873/50000)⟩, ⟨267, true, (97489/1000000)⟩, ⟨467, true, (119087/1000000)⟩, ⟨356, true, (123101/1000000)⟩, ⟨456, true, (8649/62500)⟩, ⟨478, true, (15683/125000)⟩, ⟨137, false, (294003/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨156, true, (87241/250000)⟩, ⟨56, true, (17873/50000)⟩, ⟨267, true, (97489/1000000)⟩, ⟨467, true, (119087/1000000)⟩, ⟨356, true, (123101/1000000)⟩, ⟨456, true, (8649/62500)⟩, ⟨478, true, (15683/125000)⟩, ⟨137, false, (294003/500000)⟩, ⟨357, true, (547/4000)⟩, ⟨237, false, (606781/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (21567/200000)⟩, ⟨123, true, (279/1000)⟩, ⟨138, true, (1429/5000)⟩, ⟨137, true, (12809/40000)⟩, ⟨125, true, (358991/1000000)⟩, ⟨45, true, (36107/125000)⟩, ⟨25, true, (369079/1000000)⟩, ⟨256, true, (24311/200000)⟩, ⟨127, true, (172991/1000000)⟩, ⟨15, true, (21567/200000)⟩, ⟨14, true, (107551/1000000)⟩, ⟨579, false, (1765666539/6250000000)⟩, ⟨159, false, (4403469861/12500000000)⟩, ⟨158, false, (103230468313/125000000000)⟩, ⟨145, false, (469103/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (9387/12500)⟩, ⟨135, false, (219097/250000)⟩, ⟨125, false, (413034744921/500000000000)⟩, ⟨235, false, (9387/12500)⟩, ⟨234, false, (8224523307/12500000000)⟩, ⟨38, false, (270014904587/500000000000)⟩, ⟨35, false, (219097/250000)⟩, ⟨34, false, (335600057/400000000)⟩, ⟨28, false, (141794275449/250000000000)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (530897/1000000)⟩, ⟨345, true, (30903/250000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (530897/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13, 14, 15, 17, 18, 19, 21, 22, 27, 29, 30, 31, 40, 41, 42, 43, 44, 46, 47, 50, 52, 53, 55, 56, 57, 58, 59, 61, 62, 63, 64, 67, 68, 69, 70, 71, 72, 74, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 88, 89, 91, 92, 93, 95, 98, 99, 104, 105] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [32, 51, 57, 60, 55, 8, 44], ⟨567, true, (99183/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [33, 52, 58, 61, 21, 16, 43], ⟨167, true, (136423/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [33, 6, 21, 62, 69, 14, 23], ⟨16, true, (48619/500000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [12, 50, 5, 63, 59, 53, 9], ⟨468, true, (126483/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [34, 45, 24, 59, 65, 57, 56], ⟨347, true, (93479/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [34, 5, 53, 9, 73, 23, 72], ⟨26, true, (15287/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,1, true⟩, [35, 6, 54, 10, 19, 22], ⟨126, true, (37297/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [36, 48, 22, 15, 75, 25, 74], ⟨27, true, (193877/1000000)⟩⟩]
def state5 : List Endpoint := [⟨27, true, (193877/1000000)⟩, ⟨126, true, (37297/250000)⟩, ⟨26, true, (15287/125000)⟩, ⟨347, true, (93479/500000)⟩, ⟨468, true, (126483/1000000)⟩, ⟨16, true, (48619/500000)⟩, ⟨167, true, (136423/1000000)⟩, ⟨567, true, (99183/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [15, 6, 55, 56, 60, 3], ⟨346, true, (113537/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [16, 7, 56, 57, 58, 17], ⟨356, true, (2053/15625)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [17, 8, 57, 58, 21, 52], ⟨146, false, (239111/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 5,9, true⟩, [18, 9, 58, 59, 39, 35, 34], ⟨569, false, (613813/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,6, false⟩, [38, 53, 54, 56, 69, 31, 5], ⟨267, true, (549/5000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [1, 51, 52, 12, 34, 10, 76], ⟨17, true, (95889/1000000)⟩⟩, ⟨.polynomial 28, [70, 50], ⟨48, true, (38689/200000)⟩⟩, ⟨.polynomial 0, [7, 79, 70], ⟨25, true, (379877/1000000)⟩⟩]
def state6 : List Endpoint := [⟨25, true, (379877/1000000)⟩, ⟨48, true, (38689/200000)⟩, ⟨17, true, (95889/1000000)⟩, ⟨267, true, (549/5000)⟩, ⟨569, false, (613813/1000000)⟩, ⟨146, false, (239111/500000)⟩, ⟨356, true, (2053/15625)⟩, ⟨346, true, (113537/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 29, [76, 73, 7], ⟨234, true, (299537/1000000)⟩⟩, ⟨.polynomial 30, [77, 4, 64], ⟨237, true, (1479/5000)⟩⟩, ⟨.polynomial 31, [75, 72, 14], ⟨248, true, (312483/1000000)⟩⟩, ⟨.polynomial 32, [67, 66, 17], ⟨137, true, (322423/1000000)⟩⟩, ⟨.polynomial 33, [73, 34, 70, 69, 31], ⟨358, true, (34629/250000)⟩⟩, ⟨.polynomial 34, [4, 63, 79, 16, 32], ⟨247, true, (1763/10000)⟩⟩, ⟨.polynomial 35, [80, 27, 79, 67, 11], ⟨245, true, (207883/1000000)⟩⟩, ⟨.polynomial 36, [72, 66, 2, 68, 48], ⟨345, true, (31237/250000)⟩⟩]
def state7 : List Endpoint := [⟨345, true, (31237/250000)⟩, ⟨245, true, (207883/1000000)⟩, ⟨247, true, (1763/10000)⟩, ⟨358, true, (34629/250000)⟩, ⟨137, true, (322423/1000000)⟩, ⟨248, true, (312483/1000000)⟩, ⟨237, true, (1479/5000)⟩, ⟨234, true, (299537/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 37, [91, 73, 45, 37, 54], ⟨13, true, (14319/125000)⟩⟩, ⟨.polynomial 9, [0, 65, 88, 74, 52], ⟨15, true, (54489/500000)⟩⟩, ⟨.polynomial 38, [39, 27, 74, 10, 86, 0, 60], ⟨126, true, (82837/500000)⟩⟩, ⟨.polynomial 39, [40, 91, 7, 11, 9, 1, 61], ⟨127, true, (41229/200000)⟩⟩, ⟨.polynomial 11, [76, 6, 75, 86, 8, 85, 60], ⟨167, true, (36383/250000)⟩⟩, ⟨.polynomial 40, [5, 1, 74, 11, 81, 84, 58], ⟨247, true, (22487/125000)⟩⟩, ⟨.polynomial 41, [7, 78, 35, 43, 87, 79, 41], ⟨256, true, (169881/1000000)⟩⟩, ⟨.polynomial 42, [88, 11, 34, 44, 1, 79, 42], ⟨267, true, (887/8000)⟩⟩]
def state8 : List Endpoint := [⟨267, true, (887/8000)⟩, ⟨256, true, (169881/1000000)⟩, ⟨247, true, (22487/125000)⟩, ⟨167, true, (36383/250000)⟩, ⟨127, true, (41229/200000)⟩, ⟨126, true, (82837/500000)⟩, ⟨15, true, (54489/500000)⟩, ⟨13, true, (14319/125000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨267, true, (887/8000)⟩, ⟨256, true, (169881/1000000)⟩, ⟨167, true, (36383/250000)⟩, ⟨127, true, (41229/200000)⟩, ⟨126, true, (82837/500000)⟩, ⟨15, true, (54489/500000)⟩, ⟨13, true, (14319/125000)⟩, ⟨345, true, (31237/250000)⟩, ⟨245, true, (207883/1000000)⟩, ⟨358, true, (34629/250000)⟩, ⟨137, true, (322423/1000000)⟩, ⟨248, true, (312483/1000000)⟩, ⟨234, true, (299537/1000000)⟩, ⟨25, true, (379877/1000000)⟩, ⟨48, true, (38689/200000)⟩, ⟨17, true, (95889/1000000)⟩, ⟨356, true, (2053/15625)⟩, ⟨346, true, (113537/1000000)⟩, ⟨26, true, (15287/125000)⟩, ⟨347, true, (93479/500000)⟩, ⟨468, true, (126483/1000000)⟩, ⟨237, false, (606781/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨45, true, (36107/125000)⟩, ⟨14, true, (107551/1000000)⟩, ⟨159, false, (4403469861/12500000000)⟩, ⟨158, false, (103230468313/125000000000)⟩, ⟨145, false, (469103/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (9387/12500)⟩, ⟨135, false, (219097/250000)⟩, ⟨125, false, (413034744921/500000000000)⟩, ⟨235, false, (9387/12500)⟩, ⟨234, false, (8224523307/12500000000)⟩, ⟨38, false, (270014904587/500000000000)⟩, ⟨35, false, (219097/250000)⟩, ⟨34, false, (335600057/400000000)⟩, ⟨28, false, (141794275449/250000000000)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (530897/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (530897/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 15, 16, 17, 18, 22, 23, 26, 27, 28, 41, 42, 43, 49, 54, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 86, 87, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 14, [13, 44, 55, 25, 62, 57, 28], ⟨27, true, (201883/1000000)⟩⟩, ⟨.polynomial 43, [65, 45, 6, 20, 7, 47, 32], ⟨47, true, (109049/1000000)⟩⟩, ⟨.polynomial 44, [47, 12, 11, 46, 54, 45, 24], ⟨178, true, (84177/500000)⟩⟩, ⟨.polynomial 15, [10, 63, 27, 51, 67, 23, 40], ⟨568, true, (37623/250000)⟩⟩, ⟨.polynomial 16, [55, 64, 9, 52, 10, 0, 40], ⟨168, true, (1311/12500)⟩⟩, ⟨.polynomial 45, [12, 0, 52, 53, 56, 25, 28], ⟨568, true, (175909/1000000)⟩⟩, ⟨.polynomial 17, [5, 68, 61], ⟨25, true, (387883/1000000)⟩⟩, ⟨.polynomial 18, [5, 69, 53], ⟨45, true, (295049/1000000)⟩⟩]
def state9 : List Endpoint := [⟨45, true, (295049/1000000)⟩, ⟨25, true, (387883/1000000)⟩, ⟨568, true, (175909/1000000)⟩, ⟨168, true, (1311/12500)⟩, ⟨568, true, (37623/250000)⟩, ⟨178, true, (84177/500000)⟩, ⟨47, true, (109049/1000000)⟩, ⟨27, true, (201883/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 19, [67, 9, 24], ⟨235, true, (394273/1000000)⟩⟩, ⟨.polynomial 20, [64, 12, 52], ⟨125, true, (78429/200000)⟩⟩, ⟨.polynomial 21, [60, 59, 12], ⟨137, true, (82883/250000)⟩⟩, ⟨.polynomial 22, [61, 59, 6], ⟨138, true, (909/3125)⟩⟩, ⟨.polynomial 24, [24], ⟨123, true, (299537/1000000)⟩⟩, ⟨.polynomial 27, [20], ⟨135, false, (218763/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [53, 69, 76, 13, 78, 5], ⟨357, true, (3667/25000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [54, 70, 77, 14, 21, 2, 1], ⟨137, false, (583357/1000000)⟩⟩]
def state10 : List Endpoint := [⟨137, false, (583357/1000000)⟩, ⟨357, true, (3667/25000)⟩, ⟨135, false, (218763/250000)⟩, ⟨123, true, (299537/1000000)⟩, ⟨138, true, (909/3125)⟩, ⟨137, true, (82883/250000)⟩, ⟨125, true, (78429/200000)⟩, ⟨235, true, (394273/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [55, 71, 78, 15, 30, 27, 61], ⟨478, true, (3403/25000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [55, 71, 77, 35, 9, 25, 62], ⟨456, true, (144967/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [53, 66, 78, 81, 33, 7, 15], ⟨167, true, (148949/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [53, 36, 75, 78, 12, 83, 11], ⟨56, true, (183729/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [54, 37, 76, 79, 10, 71, 67], ⟨156, true, (178591/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [55, 38, 77, 80, 76, 6, 67], ⟨567, true, (100587/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [55, 38, 23, 81, 87, 28, 27], ⟨16, true, (49927/500000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [44, 72, 23, 82, 34, 75, 6], ⟨468, true, (2082/15625)⟩⟩]
def state11 : List Endpoint := [⟨468, true, (2082/15625)⟩, ⟨16, true, (49927/500000)⟩, ⟨567, true, (100587/1000000)⟩, ⟨156, true, (178591/500000)⟩, ⟨56, true, (183729/500000)⟩, ⟨167, true, (148949/1000000)⟩, ⟨456, true, (144967/1000000)⟩, ⟨478, true, (3403/25000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [56, 67, 27, 79, 36, 31, 77], ⟨347, true, (38061/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [11, 4, 75, 41, 91, 18, 90], ⟨26, true, (124339/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,9, true⟩, [12, 5, 76, 42, 56, 52], ⟨569, false, (122257/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [13, 70, 16, 12, 93, 20, 92], ⟨27, true, (102361/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [12, 9, 77, 78, 81, 3], ⟨346, true, (4599/40000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [13, 10, 78, 79, 80, 14], ⟨356, true, (67011/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [14, 11, 79, 80, 53, 74], ⟨146, false, (7442/15625)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [59, 74, 75, 77, 43, 22, 18], ⟨237, true, (159159/500000)⟩⟩]
def state12 : List Endpoint := [⟨237, true, (159159/500000)⟩, ⟨146, false, (7442/15625)⟩, ⟨356, true, (67011/500000)⟩, ⟨346, true, (4599/40000)⟩, ⟨27, true, (102361/500000)⟩, ⟨569, false, (122257/200000)⟩, ⟨26, true, (124339/1000000)⟩, ⟨347, true, (38061/200000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨237, true, (159159/500000)⟩, ⟨146, false, (7442/15625)⟩, ⟨356, true, (67011/500000)⟩, ⟨346, true, (4599/40000)⟩, ⟨27, true, (102361/500000)⟩, ⟨569, false, (122257/200000)⟩, ⟨26, true, (124339/1000000)⟩, ⟨347, true, (38061/200000)⟩, ⟨468, true, (2082/15625)⟩, ⟨16, true, (49927/500000)⟩, ⟨567, true, (100587/1000000)⟩, ⟨56, true, (183729/500000)⟩, ⟨167, true, (148949/1000000)⟩, ⟨456, true, (144967/1000000)⟩, ⟨137, false, (583357/1000000)⟩, ⟨135, false, (218763/250000)⟩, ⟨123, true, (299537/1000000)⟩, ⟨138, true, (909/3125)⟩, ⟨568, true, (175909/1000000)⟩, ⟨256, true, (169881/1000000)⟩, ⟨126, true, (82837/500000)⟩, ⟨15, true, (54489/500000)⟩, ⟨345, true, (31237/250000)⟩, ⟨248, true, (312483/1000000)⟩, ⟨237, false, (606781/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨159, false, (4403469861/12500000000)⟩, ⟨158, false, (103230468313/125000000000)⟩, ⟨145, false, (469103/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (9387/12500)⟩, ⟨125, false, (413034744921/500000000000)⟩, ⟨235, false, (9387/12500)⟩, ⟨234, false, (8224523307/12500000000)⟩, ⟨38, false, (270014904587/500000000000)⟩, ⟨35, false, (219097/250000)⟩, ⟨28, false, (141794275449/250000000000)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (530897/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (530897/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 16, 18, 19, 20, 26, 33, 36, 37, 39, 43, 53, 54, 55, 58, 59, 60, 61, 62, 64, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 2,6, false⟩, [29, 42, 43, 45, 55, 19, 20], ⟨267, true, (122649/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [6, 40, 41, 11, 22, 10, 60], ⟨17, true, (96473/1000000)⟩⟩, ⟨.polynomial 28, [25, 39], ⟨48, true, (10833/50000)⟩⟩, ⟨.polynomial 0, [7, 63, 57], ⟨25, true, (195361/500000)⟩⟩, ⟨.polynomial 31, [59, 57, 12], ⟨248, true, (19953/62500)⟩⟩, ⟨.polynomial 32, [54, 53, 17], ⟨137, true, (334949/1000000)⟩⟩, ⟨.polynomial 46, [22, 54, 6, 55, 20], ⟨236, true, (98499/1000000)⟩⟩, ⟨.polynomial 33, [29, 24, 58, 57, 33], ⟨358, true, (69963/500000)⟩⟩]
def state13 : List Endpoint := [⟨358, true, (69963/500000)⟩, ⟨236, true, (98499/1000000)⟩, ⟨137, true, (334949/1000000)⟩, ⟨248, true, (19953/62500)⟩, ⟨25, true, (195361/500000)⟩, ⟨48, true, (10833/50000)⟩, ⟨17, true, (96473/1000000)⟩, ⟨267, true, (122649/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 35, [64, 21, 63, 54, 9], ⟨245, true, (43213/200000)⟩⟩, ⟨.polynomial 36, [59, 53, 1, 55, 37], ⟨345, true, (7839/62500)⟩⟩, ⟨.polynomial 37, [73, 60, 31, 26, 42], ⟨13, true, (117647/1000000)⟩⟩, ⟨.polynomial 9, [0, 52, 70, 61, 41], ⟨15, true, (21879/200000)⟩⟩, ⟨.polynomial 38, [28, 23, 61, 8, 5, 0, 48], ⟨126, true, (179349/1000000)⟩⟩, ⟨.polynomial 39, [29, 73, 7, 9, 13, 1, 49], ⟨127, true, (220851/1000000)⟩⟩, ⟨.polynomial 41, [5, 63, 27, 30, 69, 64, 40], ⟨256, true, (177613/1000000)⟩⟩, ⟨.polynomial 43, [77, 58, 3, 22, 4, 60, 30], ⟨47, true, (27513/250000)⟩⟩]
def state14 : List Endpoint := [⟨47, true, (27513/250000)⟩, ⟨256, true, (177613/1000000)⟩, ⟨127, true, (220851/1000000)⟩, ⟨126, true, (179349/1000000)⟩, ⟨15, true, (21879/200000)⟩, ⟨13, true, (117647/1000000)⟩, ⟨345, true, (7839/62500)⟩, ⟨245, true, (43213/200000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 44, [60, 10, 8, 59, 67, 58, 41], ⟨178, true, (172589/1000000)⟩⟩, ⟨.polynomial 16, [67, 75, 5, 64, 6, 35, 53], ⟨168, true, (27217/250000)⟩⟩, ⟨.polynomial 45, [8, 0, 64, 65, 68, 26, 44], ⟨568, true, (11449/62500)⟩⟩, ⟨.polynomial 18, [3, 79, 64], ⟨45, true, (74013/250000)⟩⟩, ⟨.polynomial 47, [13, 75, 23], ⟨234, true, (153237/500000)⟩⟩, ⟨.polynomial 19, [14, 6, 23], ⟨235, true, (205067/500000)⟩⟩, ⟨.polynomial 20, [76, 8, 64], ⟨125, true, (406851/1000000)⟩⟩, ⟨.polynomial 22, [72, 70, 5], ⟨138, true, (73717/250000)⟩⟩]
def state15 : List Endpoint := [⟨138, true, (73717/250000)⟩, ⟨125, true, (406851/1000000)⟩, ⟨235, true, (205067/500000)⟩, ⟨234, true, (153237/500000)⟩, ⟨45, true, (74013/250000)⟩, ⟨568, true, (11449/62500)⟩, ⟨168, true, (27217/250000)⟩, ⟨178, true, (172589/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 24, [3], ⟨123, true, (153237/500000)⟩⟩, ⟨.polynomial 27, [15], ⟨135, false, (54661/62500)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [64, 80, 86, 30, 88, 4], ⟨357, true, (74409/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [65, 81, 87, 31, 16, 2, 1], ⟨137, false, (581657/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [66, 82, 88, 32, 25, 23, 72], ⟨478, true, (140161/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [66, 82, 87, 35, 9, 20, 73], ⟨456, true, (146473/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [65, 77, 88, 91, 28, 24, 13], ⟨167, true, (150649/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [65, 34, 86, 24, 27, 93, 11], ⟨56, true, (368843/1000000)⟩⟩]
def state16 : List Endpoint := [⟨56, true, (368843/1000000)⟩, ⟨167, true, (150649/1000000)⟩, ⟨456, true, (146473/1000000)⟩, ⟨478, true, (140161/1000000)⟩, ⟨137, false, (581657/1000000)⟩, ⟨357, true, (74409/500000)⟩, ⟨135, false, (54661/62500)⟩, ⟨123, true, (153237/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [66, 35, 87, 25, 9, 82, 78], ⟨156, true, (359999/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [67, 36, 88, 26, 87, 6, 78], ⟨567, true, (100889/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [67, 36, 19, 27, 97, 23, 22], ⟨16, true, (100979/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [59, 83, 34, 28, 30, 86, 6], ⟨468, true, (33833/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [68, 78, 22, 90, 15, 26, 88], ⟨347, true, (38291/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [11, 4, 86, 39, 101, 33, 100], ⟨26, true, (62329/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,9, true⟩, [12, 5, 87, 40, 69, 65], ⟨569, false, (61001/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [13, 81, 33, 12, 103, 35, 102], ⟨27, true, (103511/500000)⟩⟩]
def state17 : List Endpoint := [⟨27, true, (103511/500000)⟩, ⟨569, false, (61001/100000)⟩, ⟨26, true, (62329/500000)⟩, ⟨347, true, (38291/200000)⟩, ⟨468, true, (33833/250000)⟩, ⟨16, true, (100979/1000000)⟩, ⟨567, true, (100889/1000000)⟩, ⟨156, true, (359999/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨27, true, (103511/500000)⟩, ⟨569, false, (61001/100000)⟩, ⟨26, true, (62329/500000)⟩, ⟨347, true, (38291/200000)⟩, ⟨468, true, (33833/250000)⟩, ⟨16, true, (100979/1000000)⟩, ⟨567, true, (100889/1000000)⟩, ⟨56, true, (368843/1000000)⟩, ⟨167, true, (150649/1000000)⟩, ⟨456, true, (146473/1000000)⟩, ⟨137, false, (581657/1000000)⟩, ⟨357, true, (74409/500000)⟩, ⟨135, false, (54661/62500)⟩, ⟨123, true, (153237/500000)⟩, ⟨138, true, (73717/250000)⟩, ⟨235, true, (205067/500000)⟩, ⟨234, true, (153237/500000)⟩, ⟨568, true, (11449/62500)⟩, ⟨256, true, (177613/1000000)⟩, ⟨126, true, (179349/1000000)⟩, ⟨15, true, (21879/200000)⟩, ⟨345, true, (7839/62500)⟩, ⟨248, true, (19953/62500)⟩, ⟨237, false, (606781/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨159, false, (4403469861/12500000000)⟩, ⟨158, false, (103230468313/125000000000)⟩, ⟨145, false, (469103/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (9387/12500)⟩, ⟨125, false, (413034744921/500000000000)⟩, ⟨235, false, (9387/12500)⟩, ⟨234, false, (8224523307/12500000000)⟩, ⟨38, false, (270014904587/500000000000)⟩, ⟨35, false, (219097/250000)⟩, ⟨28, false, (141794275449/250000000000)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (530897/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (530897/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 13, 14, 15, 16, 18, 19, 21, 25, 27, 28, 30, 35, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [10, 8, 47, 48, 51, 3], ⟨346, true, (23099/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [11, 9, 48, 49, 50, 12], ⟨356, true, (33689/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [12, 10, 49, 50, 27, 44], ⟨146, false, (118893/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [31, 44, 45, 47, 19, 18, 16], ⟨237, true, (20439/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,6, false⟩, [32, 45, 46, 48, 58, 22, 23], ⟨267, true, (126893/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [6, 43, 44, 11, 25, 10, 63], ⟨17, true, (19343/200000)⟩⟩, ⟨.polynomial 28, [28, 42], ⟨48, true, (221351/1000000)⟩⟩, ⟨.polynomial 0, [7, 66, 60], ⟨25, true, (196511/500000)⟩⟩]
def state18 : List Endpoint := [⟨25, true, (196511/500000)⟩, ⟨48, true, (221351/1000000)⟩, ⟨17, true, (19343/200000)⟩, ⟨267, true, (126893/1000000)⟩, ⟨237, true, (20439/62500)⟩, ⟨146, false, (118893/250000)⟩, ⟨356, true, (33689/250000)⟩, ⟨346, true, (23099/200000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 31, [62, 60, 12], ⟨248, true, (80333/250000)⟩⟩, ⟨.polynomial 32, [57, 56, 17], ⟨137, true, (336649/1000000)⟩⟩, ⟨.polynomial 46, [23, 57, 6, 58, 20], ⟨236, true, (12661/125000)⟩⟩, ⟨.polynomial 33, [32, 25, 61, 60, 36], ⟨358, true, (35203/250000)⟩⟩, ⟨.polynomial 35, [67, 21, 66, 57, 9], ⟨245, true, (27259/125000)⟩⟩, ⟨.polynomial 36, [62, 56, 1, 58, 40], ⟨345, true, (31431/250000)⟩⟩, ⟨.polynomial 37, [76, 63, 34, 27, 45], ⟨13, true, (118717/1000000)⟩⟩, ⟨.polynomial 9, [0, 55, 73, 64, 44], ⟨15, true, (5477/50000)⟩⟩]
def state19 : List Endpoint := [⟨15, true, (5477/50000)⟩, ⟨13, true, (118717/1000000)⟩, ⟨345, true, (31431/250000)⟩, ⟨245, true, (27259/125000)⟩, ⟨358, true, (35203/250000)⟩, ⟨236, true, (12661/125000)⟩, ⟨137, true, (336649/1000000)⟩, ⟨248, true, (80333/250000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 38, [29, 23, 64, 8, 5, 0, 51], ⟨126, true, (183351/1000000)⟩⟩, ⟨.polynomial 39, [30, 76, 7, 9, 13, 1, 52], ⟨127, true, (224369/1000000)⟩⟩, ⟨.polynomial 41, [5, 66, 27, 31, 72, 67, 43], ⟨256, true, (89953/500000)⟩⟩, ⟨.polynomial 43, [80, 61, 3, 22, 4, 63, 31], ⟨47, true, (110401/1000000)⟩⟩, ⟨.polynomial 44, [63, 10, 8, 62, 70, 61, 44], ⟨178, true, (1387/8000)⟩⟩, ⟨.polynomial 16, [70, 78, 5, 67, 6, 38, 56], ⟨168, true, (110083/1000000)⟩⟩, ⟨.polynomial 45, [8, 0, 67, 68, 71, 26, 47], ⟨568, true, (185447/1000000)⟩⟩, ⟨.polynomial 18, [3, 82, 67], ⟨45, true, (296401/1000000)⟩⟩]
def state20 : List Endpoint := [⟨45, true, (296401/1000000)⟩, ⟨568, true, (185447/1000000)⟩, ⟨168, true, (110083/1000000)⟩, ⟨178, true, (1387/8000)⟩, ⟨47, true, (110401/1000000)⟩, ⟨256, true, (89953/500000)⟩, ⟨127, true, (224369/1000000)⟩, ⟨126, true, (183351/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 47, [13, 78, 23], ⟨234, true, (309783/1000000)⟩⟩, ⟨.polynomial 19, [14, 6, 23], ⟨235, true, (8319/20000)⟩⟩, ⟨.polynomial 20, [79, 8, 67], ⟨125, true, (410369/1000000)⟩⟩, ⟨.polynomial 22, [75, 73, 5], ⟨138, true, (296083/1000000)⟩⟩, ⟨.polynomial 24, [3], ⟨123, true, (309783/1000000)⟩⟩, ⟨.polynomial 27, [15], ⟨135, false, (218569/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [67, 83, 89, 30, 91, 4], ⟨357, true, (149601/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [68, 84, 90, 31, 16, 2, 1], ⟨137, false, (36303/62500)⟩⟩]
def state21 : List Endpoint := [⟨137, false, (36303/62500)⟩, ⟨357, true, (149601/1000000)⟩, ⟨135, false, (218569/250000)⟩, ⟨123, true, (309783/1000000)⟩, ⟨138, true, (296083/1000000)⟩, ⟨125, true, (410369/1000000)⟩, ⟨235, true, (8319/20000)⟩, ⟨234, true, (309783/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [69, 85, 91, 32, 25, 23, 75], ⟨478, true, (70537/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [69, 85, 90, 35, 9, 20, 76], ⟨456, true, (146859/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [68, 80, 91, 94, 28, 24, 13], ⟨167, true, (37809/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [68, 34, 89, 24, 27, 96, 11], ⟨56, true, (9239/25000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [69, 35, 90, 25, 9, 85, 81], ⟨156, true, (180359/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [70, 36, 91, 26, 90, 6, 81], ⟨567, true, (101/1000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [70, 36, 19, 27, 100, 23, 22], ⟨16, true, (101391/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [62, 86, 34, 28, 30, 89, 6], ⟨468, true, (6801/50000)⟩⟩]
def state22 : List Endpoint := [⟨468, true, (6801/50000)⟩, ⟨16, true, (101391/1000000)⟩, ⟨567, true, (101/1000)⟩, ⟨156, true, (180359/500000)⟩, ⟨56, true, (9239/25000)⟩, ⟨167, true, (37809/250000)⟩, ⟨456, true, (146859/1000000)⟩, ⟨478, true, (70537/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨468, true, (6801/50000)⟩, ⟨16, true, (101391/1000000)⟩, ⟨567, true, (101/1000)⟩, ⟨156, true, (180359/500000)⟩, ⟨56, true, (9239/25000)⟩, ⟨167, true, (37809/250000)⟩, ⟨456, true, (146859/1000000)⟩, ⟨137, false, (36303/62500)⟩, ⟨357, true, (149601/1000000)⟩, ⟨135, false, (218569/250000)⟩, ⟨123, true, (309783/1000000)⟩, ⟨138, true, (296083/1000000)⟩, ⟨235, true, (8319/20000)⟩, ⟨234, true, (309783/1000000)⟩, ⟨568, true, (185447/1000000)⟩, ⟨256, true, (89953/500000)⟩, ⟨127, true, (224369/1000000)⟩, ⟨126, true, (183351/1000000)⟩, ⟨15, true, (5477/50000)⟩, ⟨345, true, (31431/250000)⟩, ⟨137, true, (336649/1000000)⟩, ⟨248, true, (80333/250000)⟩, ⟨25, true, (196511/500000)⟩, ⟨356, true, (33689/250000)⟩, ⟨237, false, (606781/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨159, false, (4403469861/12500000000)⟩, ⟨158, false, (103230468313/125000000000)⟩, ⟨145, false, (469103/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (9387/12500)⟩, ⟨125, false, (413034744921/500000000000)⟩, ⟨235, false, (9387/12500)⟩, ⟨234, false, (8224523307/12500000000)⟩, ⟨38, false, (270014904587/500000000000)⟩, ⟨35, false, (219097/250000)⟩, ⟨28, false, (141794275449/250000000000)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (530897/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (530897/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 14, 15, 17, 21, 22, 23, 24, 26, 30, 31, 32, 38, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [32, 42, 16, 54, 13, 19, 52], ⟨347, true, (9603/50000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [10, 4, 50, 24, 65, 23, 64], ⟨26, true, (62457/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,9, true⟩, [11, 5, 51, 25, 33, 29], ⟨569, false, (609627/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [12, 45, 23, 11, 67, 25, 66], ⟨27, true, (104263/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [11, 9, 52, 53, 56, 3], ⟨346, true, (115753/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [12, 10, 53, 54, 55, 13], ⟨356, true, (135069/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [13, 11, 54, 55, 32, 49], ⟨146, false, (475231/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [36, 49, 50, 52, 20, 19, 17], ⟨237, true, (33083/100000)⟩⟩]
def state23 : List Endpoint := [⟨237, true, (33083/100000)⟩, ⟨146, false, (475231/1000000)⟩, ⟨356, true, (135069/1000000)⟩, ⟨346, true, (115753/1000000)⟩, ⟨27, true, (104263/500000)⟩, ⟨569, false, (609627/1000000)⟩, ⟨26, true, (62457/500000)⟩, ⟨347, true, (9603/50000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 2,6, false⟩, [37, 50, 51, 53, 63, 23, 25], ⟨267, true, (128141/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [6, 48, 49, 11, 27, 10, 68], ⟨17, true, (96803/1000000)⟩⟩, ⟨.polynomial 28, [31, 47], ⟨48, true, (55699/250000)⟩⟩, ⟨.polynomial 0, [7, 71, 65], ⟨25, true, (197263/500000)⟩⟩, ⟨.polynomial 31, [67, 65, 12], ⟨248, true, (16101/50000)⟩⟩, ⟨.polynomial 32, [62, 61, 18], ⟨137, true, (84309/250000)⟩⟩, ⟨.polynomial 46, [24, 62, 6, 63, 21], ⟨236, true, (102569/1000000)⟩⟩, ⟨.polynomial 33, [34, 26, 66, 65, 41], ⟨358, true, (70573/500000)⟩⟩]
def state24 : List Endpoint := [⟨358, true, (70573/500000)⟩, ⟨236, true, (102569/1000000)⟩, ⟨137, true, (84309/250000)⟩, ⟨248, true, (16101/50000)⟩, ⟨25, true, (197263/500000)⟩, ⟨48, true, (55699/250000)⟩, ⟨17, true, (96803/1000000)⟩, ⟨267, true, (128141/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 35, [72, 22, 71, 62, 9], ⟨245, true, (218659/1000000)⟩⟩, ⟨.polynomial 36, [67, 61, 1, 63, 45], ⟨345, true, (125837/1000000)⟩⟩, ⟨.polynomial 37, [81, 68, 36, 28, 50], ⟨13, true, (119209/1000000)⟩⟩, ⟨.polynomial 9, [0, 60, 78, 69, 49], ⟨15, true, (54803/500000)⟩⟩, ⟨.polynomial 38, [30, 24, 69, 8, 5, 0, 56], ⟨126, true, (46331/250000)⟩⟩, ⟨.polynomial 39, [31, 81, 7, 9, 13, 1, 57], ⟨127, true, (226063/1000000)⟩⟩, ⟨.polynomial 41, [5, 71, 28, 32, 77, 72, 48], ⟨256, true, (9041/50000)⟩⟩, ⟨.polynomial 43, [85, 66, 3, 22, 4, 68, 32], ⟨47, true, (55291/500000)⟩⟩]
def state25 : List Endpoint := [⟨47, true, (55291/500000)⟩, ⟨256, true, (9041/50000)⟩, ⟨127, true, (226063/1000000)⟩, ⟨126, true, (46331/250000)⟩, ⟨15, true, (54803/500000)⟩, ⟨13, true, (119209/1000000)⟩, ⟨345, true, (125837/1000000)⟩, ⟨245, true, (218659/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 44, [68, 10, 8, 67, 75, 66, 49], ⟨178, true, (34731/200000)⟩⟩, ⟨.polynomial 16, [75, 83, 5, 72, 6, 39, 61], ⟨168, true, (110501/1000000)⟩⟩, ⟨.polynomial 45, [8, 0, 72, 73, 76, 26, 52], ⟨568, true, (186199/1000000)⟩⟩, ⟨.polynomial 18, [3, 87, 72], ⟨45, true, (148291/500000)⟩⟩, ⟨.polynomial 47, [13, 83, 23], ⟨234, true, (155661/500000)⟩⟩, ⟨.polynomial 19, [14, 6, 23], ⟨235, true, (209229/500000)⟩⟩, ⟨.polynomial 20, [84, 8, 72], ⟨125, true, (412063/1000000)⟩⟩, ⟨.polynomial 22, [80, 78, 5], ⟨138, true, (296501/1000000)⟩⟩]
def state26 : List Endpoint := [⟨138, true, (296501/1000000)⟩, ⟨125, true, (412063/1000000)⟩, ⟨235, true, (209229/500000)⟩, ⟨234, true, (155661/500000)⟩, ⟨45, true, (148291/500000)⟩, ⟨568, true, (186199/1000000)⟩, ⟨168, true, (110501/1000000)⟩, ⟨178, true, (34731/200000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 24, [3], ⟨123, true, (155661/500000)⟩⟩, ⟨.polynomial 27, [15], ⟨135, false, (874163/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [72, 88, 94, 30, 96, 4], ⟨357, true, (149939/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [73, 89, 95, 31, 16, 2, 1], ⟨137, false, (580491/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [74, 90, 96, 32, 25, 23, 80], ⟨478, true, (70681/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [74, 90, 95, 35, 9, 20, 81], ⟨456, true, (29397/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [73, 85, 96, 99, 28, 24, 13], ⟨167, true, (151443/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [73, 34, 94, 24, 27, 101, 11], ⟨56, true, (184993/500000)⟩⟩]
def state27 : List Endpoint := [⟨56, true, (184993/500000)⟩, ⟨167, true, (151443/1000000)⟩, ⟨456, true, (29397/200000)⟩, ⟨478, true, (70681/500000)⟩, ⟨137, false, (580491/1000000)⟩, ⟨357, true, (149939/1000000)⟩, ⟨135, false, (874163/1000000)⟩, ⟨123, true, (155661/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨56, true, (184993/500000)⟩, ⟨167, true, (151443/1000000)⟩, ⟨456, true, (29397/200000)⟩, ⟨478, true, (70681/500000)⟩, ⟨137, false, (580491/1000000)⟩, ⟨357, true, (149939/1000000)⟩, ⟨135, false, (874163/1000000)⟩, ⟨123, true, (155661/500000)⟩, ⟨138, true, (296501/1000000)⟩, ⟨125, true, (412063/1000000)⟩, ⟨235, true, (209229/500000)⟩, ⟨234, true, (155661/500000)⟩, ⟨568, true, (186199/1000000)⟩, ⟨256, true, (9041/50000)⟩, ⟨127, true, (226063/1000000)⟩, ⟨126, true, (46331/250000)⟩, ⟨15, true, (54803/500000)⟩, ⟨13, true, (119209/1000000)⟩, ⟨345, true, (125837/1000000)⟩, ⟨236, true, (102569/1000000)⟩, ⟨137, true, (84309/250000)⟩, ⟨248, true, (16101/50000)⟩, ⟨25, true, (197263/500000)⟩, ⟨267, true, (128141/1000000)⟩, ⟨356, true, (135069/1000000)⟩, ⟨346, true, (115753/1000000)⟩, ⟨237, false, (606781/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨159, false, (4403469861/12500000000)⟩, ⟨158, false, (103230468313/125000000000)⟩, ⟨145, false, (469103/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (9387/12500)⟩, ⟨125, false, (413034744921/500000000000)⟩, ⟨235, false, (9387/12500)⟩, ⟨234, false, (8224523307/12500000000)⟩, ⟨38, false, (270014904587/500000000000)⟩, ⟨35, false, (219097/250000)⟩, ⟨28, false, (141794275449/250000000000)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (530897/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (530897/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 17, 18, 19, 20, 21, 22, 25, 26, 27, 28, 31, 34, 35, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [36, 25, 57, 19, 9, 52, 48], ⟨156, true, (361067/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [37, 26, 58, 20, 57, 6, 48], ⟨567, true, (12631/125000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [37, 26, 15, 21, 67, 19, 18], ⟨16, true, (50789/500000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [29, 53, 26, 22, 24, 56, 6], ⟨468, true, (34069/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [38, 48, 18, 60, 15, 22, 58], ⟨347, true, (192321/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [11, 4, 56, 29, 71, 27, 70], ⟨26, true, (62539/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,9, true⟩, [12, 5, 57, 30, 39, 35], ⟨569, false, (304733/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [13, 51, 27, 12, 73, 29, 72], ⟨27, true, (209323/1000000)⟩⟩]
def state28 : List Endpoint := [⟨27, true, (209323/1000000)⟩, ⟨569, false, (304733/500000)⟩, ⟨26, true, (62539/500000)⟩, ⟨347, true, (192321/1000000)⟩, ⟨468, true, (34069/250000)⟩, ⟨16, true, (50789/500000)⟩, ⟨567, true, (12631/125000)⟩, ⟨156, true, (361067/1000000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [12, 9, 58, 59, 62, 3], ⟨346, true, (57933/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [13, 10, 59, 60, 61, 14], ⟨356, true, (67603/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [14, 11, 60, 61, 38, 55], ⟨146, false, (475079/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [42, 55, 56, 58, 22, 21, 18], ⟨237, true, (332561/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,6, false⟩, [43, 56, 57, 59, 69, 25, 27], ⟨267, true, (128713/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [6, 54, 55, 11, 29, 10, 74], ⟨17, true, (48421/500000)⟩⟩, ⟨.polynomial 28, [35, 53], ⟨48, true, (223273/1000000)⟩⟩, ⟨.polynomial 0, [7, 77, 71], ⟨25, true, (395323/1000000)⟩⟩]
def state29 : List Endpoint := [⟨25, true, (395323/1000000)⟩, ⟨48, true, (223273/1000000)⟩, ⟨17, true, (48421/500000)⟩, ⟨267, true, (128713/1000000)⟩, ⟨237, true, (332561/1000000)⟩, ⟨146, false, (475079/1000000)⟩, ⟨356, true, (67603/500000)⟩, ⟨346, true, (57933/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 31, [73, 71, 12], ⟨248, true, (80569/250000)⟩⟩, ⟨.polynomial 32, [68, 67, 18], ⟨137, true, (337443/1000000)⟩⟩, ⟨.polynomial 46, [25, 68, 6, 69, 22], ⟨236, true, (20631/200000)⟩⟩, ⟨.polynomial 33, [37, 27, 72, 71, 47], ⟨358, true, (70633/500000)⟩⟩, ⟨.polynomial 35, [78, 22, 77, 68, 9], ⟨245, true, (21887/100000)⟩⟩, ⟨.polynomial 36, [73, 67, 1, 69, 51], ⟨345, true, (125877/1000000)⟩⟩, ⟨.polynomial 37, [87, 74, 38, 29, 56], ⟨13, true, (59719/500000)⟩⟩, ⟨.polynomial 9, [0, 66, 84, 75, 55], ⟨15, true, (109637/1000000)⟩⟩]
def state30 : List Endpoint := [⟨15, true, (109637/1000000)⟩, ⟨13, true, (59719/500000)⟩, ⟨345, true, (125877/1000000)⟩, ⟨245, true, (21887/100000)⟩, ⟨358, true, (70633/500000)⟩, ⟨236, true, (20631/200000)⟩, ⟨137, true, (337443/1000000)⟩, ⟨248, true, (80569/250000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 38, [31, 24, 75, 8, 5, 0, 62], ⟨126, true, (93143/500000)⟩⟩, ⟨.polynomial 39, [32, 87, 7, 9, 13, 1, 63], ⟨127, true, (113427/500000)⟩⟩, ⟨.polynomial 41, [5, 77, 28, 33, 83, 78, 54], ⟨256, true, (36243/200000)⟩⟩, ⟨.polynomial 43, [91, 72, 3, 22, 4, 74, 33], ⟨47, true, (5533/50000)⟩⟩, ⟨.polynomial 44, [74, 10, 8, 73, 81, 72, 55], ⟨178, true, (86877/500000)⟩⟩, ⟨.polynomial 16, [81, 89, 5, 78, 6, 41, 67], ⟨168, true, (22131/200000)⟩⟩, ⟨.polynomial 45, [8, 0, 78, 79, 82, 26, 58], ⟨568, true, (186479/1000000)⟩⟩, ⟨.polynomial 18, [3, 93, 78], ⟨45, true, (14833/50000)⟩⟩]
def state31 : List Endpoint := [⟨45, true, (14833/50000)⟩, ⟨568, true, (186479/1000000)⟩, ⟨168, true, (22131/200000)⟩, ⟨178, true, (86877/500000)⟩, ⟨47, true, (5533/50000)⟩, ⟨256, true, (36243/200000)⟩, ⟨127, true, (113427/500000)⟩, ⟨126, true, (93143/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨45, true, (14833/50000)⟩, ⟨568, true, (186479/1000000)⟩, ⟨168, true, (22131/200000)⟩, ⟨178, true, (86877/500000)⟩, ⟨256, true, (36243/200000)⟩, ⟨127, true, (113427/500000)⟩, ⟨126, true, (93143/500000)⟩, ⟨15, true, (109637/1000000)⟩, ⟨13, true, (59719/500000)⟩, ⟨345, true, (125877/1000000)⟩, ⟨245, true, (21887/100000)⟩, ⟨236, true, (20631/200000)⟩, ⟨137, true, (337443/1000000)⟩, ⟨248, true, (80569/250000)⟩, ⟨25, true, (395323/1000000)⟩, ⟨48, true, (223273/1000000)⟩, ⟨17, true, (48421/500000)⟩, ⟨267, true, (128713/1000000)⟩, ⟨356, true, (67603/500000)⟩, ⟨346, true, (57933/500000)⟩, ⟨27, true, (209323/1000000)⟩, ⟨26, true, (62539/500000)⟩, ⟨237, false, (606781/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨159, false, (4403469861/12500000000)⟩, ⟨158, false, (103230468313/125000000000)⟩, ⟨145, false, (469103/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (9387/12500)⟩, ⟨125, false, (413034744921/500000000000)⟩, ⟨235, false, (9387/12500)⟩, ⟨234, false, (8224523307/12500000000)⟩, ⟨38, false, (270014904587/500000000000)⟩, ⟨35, false, (219097/250000)⟩, ⟨28, false, (141794275449/250000000000)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (530897/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (530897/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24, 26, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 47, [11, 53, 19], ⟨234, true, (312021/1000000)⟩⟩, ⟨.polynomial 19, [12, 5, 19], ⟨235, true, (52447/125000)⟩⟩, ⟨.polynomial 20, [54, 7, 42], ⟨125, true, (206427/500000)⟩⟩, ⟨.polynomial 22, [50, 48, 5], ⟨138, true, (59331/200000)⟩⟩, ⟨.polynomial 24, [3], ⟨123, true, (312021/1000000)⟩⟩, ⟨.polynomial 27, [14], ⟨135, false, (874123/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [42, 58, 64, 26, 66, 4], ⟨357, true, (15009/100000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [43, 59, 65, 27, 15, 2, 1], ⟨137, false, (580337/1000000)⟩⟩]
def state32 : List Endpoint := [⟨137, false, (580337/1000000)⟩, ⟨357, true, (15009/100000)⟩, ⟨135, false, (874123/1000000)⟩, ⟨123, true, (312021/1000000)⟩, ⟨138, true, (59331/200000)⟩, ⟨125, true, (206427/500000)⟩, ⟨235, true, (52447/125000)⟩, ⟨234, true, (312021/1000000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [44, 60, 66, 28, 23, 21, 50], ⟨478, true, (7073/50000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [44, 60, 65, 30, 9, 19, 51], ⟨456, true, (147033/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [43, 55, 66, 69, 26, 22, 13], ⟨167, true, (151521/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [43, 30, 64, 22, 25, 71, 11], ⟨56, true, (92549/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [44, 31, 65, 23, 9, 60, 56], ⟨156, true, (361229/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [45, 32, 66, 24, 65, 6, 56], ⟨567, true, (101069/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [45, 32, 18, 25, 75, 22, 21], ⟨16, true, (20333/200000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [37, 61, 32, 26, 28, 64, 6], ⟨468, true, (136379/1000000)⟩⟩]
def state33 : List Endpoint := [⟨468, true, (136379/1000000)⟩, ⟨16, true, (20333/200000)⟩, ⟨567, true, (101069/1000000)⟩, ⟨156, true, (361229/1000000)⟩, ⟨56, true, (92549/250000)⟩, ⟨167, true, (151521/1000000)⟩, ⟨456, true, (147033/1000000)⟩, ⟨478, true, (7073/50000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [46, 56, 21, 68, 15, 25, 66], ⟨347, true, (192431/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [11, 4, 64, 35, 79, 31, 78], ⟨26, true, (31291/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,9, true⟩, [12, 5, 65, 36, 47, 43], ⟨569, false, (609397/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [13, 59, 31, 12, 81, 33, 80], ⟨27, true, (209707/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [12, 9, 66, 67, 70, 3], ⟨346, true, (57957/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [13, 10, 67, 68, 69, 14], ⟨356, true, (67633/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [14, 11, 68, 69, 46, 63], ⟨146, false, (237507/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [50, 63, 64, 66, 22, 21, 18], ⟨237, true, (333343/1000000)⟩⟩]
def state34 : List Endpoint := [⟨237, true, (333343/1000000)⟩, ⟨146, false, (237507/500000)⟩, ⟨356, true, (67633/500000)⟩, ⟨346, true, (57957/500000)⟩, ⟨27, true, (209707/1000000)⟩, ⟨569, false, (609397/1000000)⟩, ⟨26, true, (31291/250000)⟩, ⟨347, true, (192431/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 2,6, false⟩, [51, 64, 65, 67, 77, 28, 30], ⟨267, true, (64491/500000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [6, 62, 63, 11, 32, 10, 82], ⟨17, true, (96861/1000000)⟩⟩, ⟨.polynomial 28, [39, 61], ⟨48, true, (4469/20000)⟩⟩, ⟨.polynomial 0, [7, 85, 79], ⟨25, true, (395707/1000000)⟩⟩, ⟨.polynomial 31, [81, 79, 12], ⟨248, true, (322379/1000000)⟩⟩, ⟨.polynomial 32, [76, 75, 18], ⟨137, true, (337521/1000000)⟩⟩, ⟨.polynomial 46, [25, 76, 6, 77, 22], ⟨236, true, (5171/50000)⟩⟩, ⟨.polynomial 33, [40, 27, 80, 79, 55], ⟨358, true, (141309/1000000)⟩⟩]
def state35 : List Endpoint := [⟨358, true, (141309/1000000)⟩, ⟨236, true, (5171/50000)⟩, ⟨137, true, (337521/1000000)⟩, ⟨248, true, (322379/1000000)⟩, ⟨25, true, (395707/1000000)⟩, ⟨48, true, (4469/20000)⟩, ⟨17, true, (96861/1000000)⟩, ⟨267, true, (64491/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨358, true, (141309/1000000)⟩, ⟨236, true, (5171/50000)⟩, ⟨137, true, (337521/1000000)⟩, ⟨248, true, (322379/1000000)⟩, ⟨25, true, (395707/1000000)⟩, ⟨48, true, (4469/20000)⟩, ⟨17, true, (96861/1000000)⟩, ⟨267, true, (64491/500000)⟩, ⟨237, true, (333343/1000000)⟩, ⟨146, false, (237507/500000)⟩, ⟨356, true, (67633/500000)⟩, ⟨346, true, (57957/500000)⟩, ⟨27, true, (209707/1000000)⟩, ⟨26, true, (31291/250000)⟩, ⟨347, true, (192431/1000000)⟩, ⟨468, true, (136379/1000000)⟩, ⟨56, true, (92549/250000)⟩, ⟨456, true, (147033/1000000)⟩, ⟨135, false, (874123/1000000)⟩, ⟨123, true, (312021/1000000)⟩, ⟨568, true, (186479/1000000)⟩, ⟨15, true, (109637/1000000)⟩, ⟨237, false, (606781/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨159, false, (4403469861/12500000000)⟩, ⟨158, false, (103230468313/125000000000)⟩, ⟨145, false, (469103/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (9387/12500)⟩, ⟨125, false, (413034744921/500000000000)⟩, ⟨235, false, (9387/12500)⟩, ⟨234, false, (8224523307/12500000000)⟩, ⟨38, false, (270014904587/500000000000)⟩, ⟨35, false, (219097/250000)⟩, ⟨28, false, (141794275449/250000000000)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (530897/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (530897/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 20, 22, 26, 27, 33, 39, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 35, [54, 17, 53, 44, 9], ⟨245, true, (109477/500000)⟩⟩, ⟨.polynomial 36, [49, 43, 1, 45, 27], ⟨345, true, (31473/250000)⟩⟩, ⟨.polynomial 37, [63, 50, 23, 21, 32], ⟨13, true, (119543/1000000)⟩⟩, ⟨.polynomial 9, [0, 42, 60, 51, 31], ⟨15, true, (109651/1000000)⟩⟩, ⟨.polynomial 38, [23, 20, 51, 8, 5, 0, 38], ⟨126, true, (46683/250000)⟩⟩, ⟨.polynomial 39, [24, 63, 7, 9, 13, 1, 39], ⟨127, true, (45443/200000)⟩⟩, ⟨.polynomial 41, [5, 53, 23, 25, 59, 54, 30], ⟨256, true, (181389/1000000)⟩⟩, ⟨.polynomial 43, [67, 48, 3, 21, 4, 50, 25], ⟨47, true, (110693/1000000)⟩⟩]
def state36 : List Endpoint := [⟨47, true, (110693/1000000)⟩, ⟨256, true, (181389/1000000)⟩, ⟨127, true, (45443/200000)⟩, ⟨126, true, (46683/250000)⟩, ⟨15, true, (109651/1000000)⟩, ⟨13, true, (119543/1000000)⟩, ⟨345, true, (31473/250000)⟩, ⟨245, true, (109477/500000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 44, [50, 10, 8, 49, 57, 48, 31], ⟨178, true, (173791/1000000)⟩⟩, ⟨.polynomial 16, [57, 65, 5, 54, 6, 29, 43], ⟨168, true, (110717/1000000)⟩⟩, ⟨.polynomial 45, [8, 0, 54, 55, 58, 25, 34], ⟨568, true, (186591/1000000)⟩⟩, ⟨.polynomial 18, [3, 69, 54], ⟨45, true, (296693/1000000)⟩⟩, ⟨.polynomial 47, [13, 65, 23], ⟨234, true, (156167/500000)⟩⟩, ⟨.polynomial 19, [14, 6, 23], ⟨235, true, (16803/40000)⟩⟩, ⟨.polynomial 20, [66, 8, 54], ⟨125, true, (82643/200000)⟩⟩, ⟨.polynomial 22, [62, 60, 5], ⟨138, true, (296717/1000000)⟩⟩]
def state37 : List Endpoint := [⟨138, true, (296717/1000000)⟩, ⟨125, true, (82643/200000)⟩, ⟨235, true, (16803/40000)⟩, ⟨234, true, (156167/500000)⟩, ⟨45, true, (296693/1000000)⟩, ⟨568, true, (186591/1000000)⟩, ⟨168, true, (110717/1000000)⟩, ⟨178, true, (173791/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 24, [3], ⟨123, true, (156167/500000)⟩⟩, ⟨.polynomial 27, [15], ⟨135, false, (218527/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [54, 70, 76, 30, 78, 4], ⟨357, true, (150157/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [55, 71, 77, 31, 16, 2, 1], ⟨137, false, (58027/100000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [56, 72, 78, 32, 25, 23, 62], ⟨478, true, (70749/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [56, 72, 77, 34, 9, 20, 63], ⟨456, true, (36763/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [55, 67, 78, 81, 28, 24, 13], ⟨167, true, (75777/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [55, 34, 76, 24, 27, 83, 11], ⟨56, true, (185147/500000)⟩⟩]
def state38 : List Endpoint := [⟨56, true, (185147/500000)⟩, ⟨167, true, (75777/500000)⟩, ⟨456, true, (36763/250000)⟩, ⟨478, true, (70749/500000)⟩, ⟨137, false, (58027/100000)⟩, ⟨357, true, (150157/1000000)⟩, ⟨135, false, (218527/250000)⟩, ⟨123, true, (156167/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [56, 35, 77, 25, 9, 72, 68], ⟨156, true, (361303/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [57, 36, 78, 26, 77, 6, 68], ⟨567, true, (50539/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [57, 36, 19, 27, 87, 23, 22], ⟨16, true, (12713/125000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [49, 73, 34, 28, 30, 76, 6], ⟨468, true, (68211/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [58, 68, 22, 80, 15, 26, 78], ⟨347, true, (192477/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [11, 4, 76, 39, 91, 33, 90], ⟨26, true, (62603/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,9, true⟩, [12, 5, 77, 40, 59, 55], ⟨569, false, (76171/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [13, 71, 33, 12, 93, 35, 92], ⟨27, true, (52471/250000)⟩⟩]
def state39 : List Endpoint := [⟨27, true, (52471/250000)⟩, ⟨569, false, (76171/125000)⟩, ⟨26, true, (62603/500000)⟩, ⟨347, true, (192477/1000000)⟩, ⟨468, true, (68211/500000)⟩, ⟨16, true, (12713/125000)⟩, ⟨567, true, (50539/500000)⟩, ⟨156, true, (361303/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [12, 9, 78, 79, 82, 3], ⟨346, true, (23187/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [13, 10, 79, 80, 81, 14], ⟨356, true, (135293/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [14, 11, 80, 81, 58, 75], ⟨146, false, (237493/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [62, 75, 76, 78, 22, 21, 18], ⟨237, true, (333693/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,6, false⟩, [63, 76, 77, 79, 89, 29, 31], ⟨267, true, (25821/200000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [6, 74, 75, 11, 33, 10, 94], ⟨17, true, (96869/1000000)⟩⟩, ⟨.polynomial 28, [41, 73], ⟨48, true, (223521/1000000)⟩⟩, ⟨.polynomial 0, [7, 97, 91], ⟨25, true, (98971/250000)⟩⟩]
def state40 : List Endpoint := [⟨25, true, (98971/250000)⟩, ⟨48, true, (223521/1000000)⟩, ⟨17, true, (96869/1000000)⟩, ⟨267, true, (25821/200000)⟩, ⟨237, true, (333693/1000000)⟩, ⟨146, false, (237493/500000)⟩, ⟨356, true, (135293/1000000)⟩, ⟨346, true, (23187/200000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨25, true, (98971/250000)⟩, ⟨48, true, (223521/1000000)⟩, ⟨17, true, (96869/1000000)⟩, ⟨267, true, (25821/200000)⟩, ⟨237, true, (333693/1000000)⟩, ⟨146, false, (237493/500000)⟩, ⟨356, true, (135293/1000000)⟩, ⟨346, true, (23187/200000)⟩, ⟨27, true, (52471/250000)⟩, ⟨26, true, (62603/500000)⟩, ⟨347, true, (192477/1000000)⟩, ⟨468, true, (68211/500000)⟩, ⟨56, true, (185147/500000)⟩, ⟨167, true, (75777/500000)⟩, ⟨456, true, (36763/250000)⟩, ⟨137, false, (58027/100000)⟩, ⟨135, false, (218527/250000)⟩, ⟨123, true, (156167/500000)⟩, ⟨138, true, (296717/1000000)⟩, ⟨568, true, (186591/1000000)⟩, ⟨15, true, (109651/1000000)⟩, ⟨345, true, (31473/250000)⟩, ⟨237, false, (606781/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨159, false, (4403469861/12500000000)⟩, ⟨158, false, (103230468313/125000000000)⟩, ⟨145, false, (469103/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (9387/12500)⟩, ⟨125, false, (413034744921/500000000000)⟩, ⟨235, false, (9387/12500)⟩, ⟨234, false, (8224523307/12500000000)⟩, ⟨38, false, (270014904587/500000000000)⟩, ⟨35, false, (219097/250000)⟩, ⟨28, false, (141794275449/250000000000)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (530897/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (530897/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 16, 17, 18, 20, 22, 23, 24, 29, 36, 38, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.polynomial 31, [53, 51, 11], ⟨248, true, (161211/500000)⟩⟩, ⟨.polynomial 32, [48, 47, 14], ⟨137, true, (168777/500000)⟩⟩, ⟨.polynomial 46, [19, 48, 6, 49, 17], ⟨236, true, (51769/500000)⟩⟩, ⟨.polynomial 33, [24, 21, 52, 51, 27], ⟨358, true, (70663/500000)⟩⟩, ⟨.polynomial 35, [58, 18, 57, 48, 9], ⟨245, true, (54747/250000)⟩⟩, ⟨.polynomial 36, [53, 47, 1, 49, 31], ⟨345, true, (125897/1000000)⟩⟩, ⟨.polynomial 37, [67, 54, 26, 23, 36], ⟨13, true, (11959/100000)⟩⟩, ⟨.polynomial 9, [0, 46, 64, 55, 35], ⟨15, true, (109657/1000000)⟩⟩]
def state41 : List Endpoint := [⟨15, true, (109657/1000000)⟩, ⟨13, true, (11959/100000)⟩, ⟨345, true, (125897/1000000)⟩, ⟨245, true, (54747/250000)⟩, ⟨358, true, (70663/500000)⟩, ⟨236, true, (51769/500000)⟩, ⟨137, true, (168777/500000)⟩, ⟨248, true, (161211/500000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 38, [25, 20, 55, 8, 5, 0, 42], ⟨126, true, (186933/1000000)⟩⟩, ⟨.polynomial 39, [26, 67, 7, 9, 13, 1, 43], ⟨127, true, (227377/1000000)⟩⟩, ⟨.polynomial 41, [5, 57, 24, 27, 63, 58, 34], ⟨256, true, (90733/500000)⟩⟩, ⟨.polynomial 43, [71, 52, 3, 21, 4, 54, 27], ⟨47, true, (110707/1000000)⟩⟩, ⟨.polynomial 44, [54, 10, 8, 53, 61, 52, 35], ⟨178, true, (86903/500000)⟩⟩, ⟨.polynomial 16, [61, 69, 5, 58, 6, 32, 47], ⟨168, true, (110743/1000000)⟩⟩, ⟨.polynomial 45, [8, 0, 58, 59, 62, 25, 38], ⟨568, true, (93319/500000)⟩⟩, ⟨.polynomial 18, [3, 73, 58], ⟨45, true, (296707/1000000)⟩⟩]
def state42 : List Endpoint := [⟨45, true, (296707/1000000)⟩, ⟨568, true, (93319/500000)⟩, ⟨168, true, (110743/1000000)⟩, ⟨178, true, (86903/500000)⟩, ⟨47, true, (110707/1000000)⟩, ⟨256, true, (90733/500000)⟩, ⟨127, true, (227377/1000000)⟩, ⟨126, true, (186933/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 47, [13, 69, 23], ⟨234, true, (312473/1000000)⟩⟩, ⟨.polynomial 19, [14, 6, 23], ⟨235, true, (420297/1000000)⟩⟩, ⟨.polynomial 20, [70, 8, 58], ⟨125, true, (413377/1000000)⟩⟩, ⟨.polynomial 22, [66, 64, 5], ⟨138, true, (296743/1000000)⟩⟩, ⟨.polynomial 24, [3], ⟨123, true, (312473/1000000)⟩⟩, ⟨.polynomial 27, [15], ⟨135, false, (874103/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [58, 74, 80, 30, 82, 4], ⟨357, true, (150187/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [59, 75, 81, 31, 16, 2, 1], ⟨137, false, (580241/1000000)⟩⟩]
def state43 : List Endpoint := [⟨137, false, (580241/1000000)⟩, ⟨357, true, (150187/1000000)⟩, ⟨135, false, (874103/1000000)⟩, ⟨123, true, (312473/1000000)⟩, ⟨138, true, (296743/1000000)⟩, ⟨125, true, (413377/1000000)⟩, ⟨235, true, (420297/1000000)⟩, ⟨234, true, (312473/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [60, 76, 82, 32, 25, 23, 66], ⟨478, true, (70757/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [60, 76, 81, 34, 9, 20, 67], ⟨456, true, (7353/50000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [59, 71, 82, 85, 28, 24, 13], ⟨167, true, (151567/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [59, 34, 80, 24, 8, 75, 71], ⟨156, true, (45167/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [60, 35, 81, 25, 80, 5, 71], ⟨567, true, (101083/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [60, 35, 18, 26, 90, 22, 21], ⟨16, true, (101721/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [52, 76, 33, 27, 29, 79, 5], ⟨468, true, (136441/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [61, 71, 21, 83, 14, 25, 81], ⟨347, true, (192497/1000000)⟩⟩]
def state44 : List Endpoint := [⟨347, true, (192497/1000000)⟩, ⟨468, true, (136441/1000000)⟩, ⟨16, true, (101721/1000000)⟩, ⟨567, true, (101083/1000000)⟩, ⟨156, true, (45167/125000)⟩, ⟨167, true, (151567/1000000)⟩, ⟨456, true, (7353/50000)⟩, ⟨478, true, (70757/500000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [10, 4, 79, 38, 94, 32, 93], ⟨26, true, (5009/40000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,9, true⟩, [11, 5, 80, 39, 62, 58], ⟨569, false, (121871/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [12, 74, 32, 11, 96, 34, 95], ⟨27, true, (41993/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [11, 8, 81, 82, 85, 3], ⟨346, true, (14493/125000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [12, 9, 82, 83, 84, 13], ⟨356, true, (16913/125000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [13, 10, 83, 84, 61, 78], ⟨146, false, (474973/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [65, 78, 79, 81, 21, 20, 17], ⟨237, true, (333849/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,6, false⟩, [66, 79, 80, 82, 92, 28, 30], ⟨267, true, (3229/25000)⟩⟩]
def state45 : List Endpoint := [⟨267, true, (3229/25000)⟩, ⟨237, true, (333849/1000000)⟩, ⟨146, false, (474973/1000000)⟩, ⟨356, true, (16913/125000)⟩, ⟨346, true, (14493/125000)⟩, ⟨27, true, (41993/200000)⟩, ⟨569, false, (121871/200000)⟩, ⟨26, true, (5009/40000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨267, true, (3229/25000)⟩, ⟨237, true, (333849/1000000)⟩, ⟨146, false, (474973/1000000)⟩, ⟨356, true, (16913/125000)⟩, ⟨346, true, (14493/125000)⟩, ⟨27, true, (41993/200000)⟩, ⟨569, false, (121871/200000)⟩, ⟨26, true, (5009/40000)⟩, ⟨347, true, (192497/1000000)⟩, ⟨468, true, (136441/1000000)⟩, ⟨16, true, (101721/1000000)⟩, ⟨567, true, (101083/1000000)⟩, ⟨167, true, (151567/1000000)⟩, ⟨456, true, (7353/50000)⟩, ⟨137, false, (580241/1000000)⟩, ⟨135, false, (874103/1000000)⟩, ⟨123, true, (312473/1000000)⟩, ⟨138, true, (296743/1000000)⟩, ⟨568, true, (93319/500000)⟩, ⟨15, true, (109657/1000000)⟩, ⟨345, true, (125897/1000000)⟩, ⟨248, true, (161211/500000)⟩, ⟨237, false, (606781/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨159, false, (4403469861/12500000000)⟩, ⟨158, false, (103230468313/125000000000)⟩, ⟨145, false, (469103/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (9387/12500)⟩, ⟨125, false, (413034744921/500000000000)⟩, ⟨235, false, (9387/12500)⟩, ⟨234, false, (8224523307/12500000000)⟩, ⟨38, false, (270014904587/500000000000)⟩, ⟨35, false, (219097/250000)⟩, ⟨28, false, (141794275449/250000000000)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (530897/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (530897/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 18, 19, 20, 25, 32, 34, 39, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [6, 37, 38, 11, 19, 10, 57], ⟨17, true, (96873/1000000)⟩⟩, ⟨.polynomial 28, [22, 36], ⟨48, true, (223551/1000000)⟩⟩, ⟨.polynomial 0, [7, 60, 54], ⟨25, true, (79193/200000)⟩⟩, ⟨.polynomial 31, [56, 54, 12], ⟨248, true, (322441/1000000)⟩⟩, ⟨.polynomial 32, [51, 50, 16], ⟨137, true, (337567/1000000)⟩⟩, ⟨.polynomial 46, [21, 51, 6, 52, 19], ⟨236, true, (103591/1000000)⟩⟩, ⟨.polynomial 33, [26, 23, 55, 54, 30], ⟨358, true, (35333/250000)⟩⟩, ⟨.polynomial 35, [61, 20, 60, 51, 9], ⟨245, true, (219003/1000000)⟩⟩]
def state46 : List Endpoint := [⟨245, true, (219003/1000000)⟩, ⟨358, true, (35333/250000)⟩, ⟨236, true, (103591/1000000)⟩, ⟨137, true, (337567/1000000)⟩, ⟨248, true, (322441/1000000)⟩, ⟨25, true, (79193/200000)⟩, ⟨48, true, (223551/1000000)⟩, ⟨17, true, (96873/1000000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 36, [56, 50, 1, 52, 34], ⟨345, true, (125899/1000000)⟩⟩, ⟨.polynomial 37, [70, 57, 28, 25, 39], ⟨13, true, (11961/100000)⟩⟩, ⟨.polynomial 9, [0, 49, 67, 58, 38], ⟨15, true, (5483/50000)⟩⟩, ⟨.polynomial 39, [27, 69, 6, 8, 12, 0, 45], ⟨127, true, (4549/20000)⟩⟩, ⟨.polynomial 41, [4, 59, 25, 28, 65, 60, 36], ⟨256, true, (363/2000)⟩⟩, ⟨.polynomial 43, [73, 54, 2, 21, 3, 56, 28], ⟨47, true, (110713/1000000)⟩⟩, ⟨.polynomial 44, [56, 9, 7, 55, 63, 54, 37], ⟨178, true, (43453/250000)⟩⟩, ⟨.polynomial 16, [63, 71, 4, 60, 5, 33, 49], ⟨168, true, (55377/500000)⟩⟩]
def state47 : List Endpoint := [⟨168, true, (55377/500000)⟩, ⟨178, true, (43453/250000)⟩, ⟨47, true, (110713/1000000)⟩, ⟨256, true, (363/2000)⟩, ⟨127, true, (4549/20000)⟩, ⟨15, true, (5483/50000)⟩, ⟨13, true, (11961/100000)⟩, ⟨345, true, (125899/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 18, [2, 74, 59], ⟨45, true, (296713/1000000)⟩⟩, ⟨.polynomial 47, [11, 70, 21], ⟨234, true, (62507/200000)⟩⟩, ⟨.polynomial 19, [12, 5, 21], ⟨235, true, (84079/200000)⟩⟩, ⟨.polynomial 20, [71, 7, 59], ⟨125, true, (8269/20000)⟩⟩, ⟨.polynomial 22, [67, 65, 4], ⟨138, true, (148377/500000)⟩⟩, ⟨.polynomial 24, [3], ⟨123, true, (62507/200000)⟩⟩, ⟨.polynomial 27, [13], ⟨135, false, (874101/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [59, 75, 81, 28, 83, 4], ⟨357, true, (150201/1000000)⟩⟩]
def state48 : List Endpoint := [⟨357, true, (150201/1000000)⟩, ⟨135, false, (874101/1000000)⟩, ⟨123, true, (62507/200000)⟩, ⟨138, true, (148377/500000)⟩, ⟨125, true, (8269/20000)⟩, ⟨235, true, (84079/200000)⟩, ⟨234, true, (62507/200000)⟩, ⟨45, true, (296713/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [60, 76, 82, 29, 14, 2, 1], ⟨137, false, (580229/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [61, 77, 83, 30, 23, 21, 67], ⟨478, true, (1769/12500)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [61, 77, 82, 33, 9, 18, 68], ⟨456, true, (147063/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [60, 72, 83, 86, 26, 22, 12], ⟨167, true, (151573/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [60, 32, 81, 22, 8, 76, 72], ⟨156, true, (7227/20000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [61, 33, 82, 23, 81, 5, 72], ⟨567, true, (20217/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [61, 33, 17, 24, 91, 20, 19], ⟨16, true, (101729/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [53, 77, 31, 25, 27, 80, 5], ⟨468, true, (136449/1000000)⟩⟩]
def state49 : List Endpoint := [⟨468, true, (136449/1000000)⟩, ⟨16, true, (101729/1000000)⟩, ⟨567, true, (20217/200000)⟩, ⟨156, true, (7227/20000)⟩, ⟨167, true, (151573/1000000)⟩, ⟨456, true, (147063/1000000)⟩, ⟨478, true, (1769/12500)⟩, ⟨137, false, (580229/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨468, true, (136449/1000000)⟩, ⟨16, true, (101729/1000000)⟩, ⟨567, true, (20217/200000)⟩, ⟨156, true, (7227/20000)⟩, ⟨167, true, (151573/1000000)⟩, ⟨456, true, (147063/1000000)⟩, ⟨137, false, (580229/1000000)⟩, ⟨357, true, (150201/1000000)⟩, ⟨135, false, (874101/1000000)⟩, ⟨123, true, (62507/200000)⟩, ⟨138, true, (148377/500000)⟩, ⟨235, true, (84079/200000)⟩, ⟨234, true, (62507/200000)⟩, ⟨127, true, (4549/20000)⟩, ⟨15, true, (5483/50000)⟩, ⟨345, true, (125899/1000000)⟩, ⟨137, true, (337567/1000000)⟩, ⟨25, true, (79193/200000)⟩, ⟨356, true, (16913/125000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨159, false, (4403469861/12500000000)⟩, ⟨158, false, (103230468313/125000000000)⟩, ⟨145, false, (469103/1000000)⟩, ⟨359, false, (9387/12500)⟩, ⟨125, false, (413034744921/500000000000)⟩, ⟨38, false, (270014904587/500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (530897/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (530897/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 14, 20, 21, 23, 27, 29, 35, 55, 56, 57, 58, 59, 61, 62, 65, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [25, 31, 13, 43, 12, 15, 41], ⟨347, true, (38501/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [9, 4, 39, 19, 54, 18, 53], ⟨26, true, (125233/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,9, true⟩, [10, 5, 40, 20, 26, 23], ⟨569, false, (609349/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [11, 34, 19, 10, 56, 20, 55], ⟨27, true, (210001/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [10, 8, 41, 42, 45, 3], ⟨346, true, (115947/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [11, 9, 42, 43, 44, 12], ⟨356, true, (135309/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [12, 10, 43, 44, 26, 38], ⟨146, false, (59371/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [30, 38, 39, 41, 19, 18, 16], ⟨237, true, (166959/500000)⟩⟩]
def state50 : List Endpoint := [⟨237, true, (166959/500000)⟩, ⟨146, false, (59371/125000)⟩, ⟨356, true, (135309/1000000)⟩, ⟨346, true, (115947/1000000)⟩, ⟨27, true, (210001/1000000)⟩, ⟨569, false, (609349/1000000)⟩, ⟨26, true, (125233/1000000)⟩, ⟨347, true, (38501/200000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [5, 36, 37, 10, 22, 9, 56], ⟨17, true, (48437/500000)⟩⟩, ⟨.polynomial 1, [7, 56, 51], ⟨28, true, (311233/1000000)⟩⟩, ⟨.polynomial 31, [54, 52, 10], ⟨248, true, (322449/1000000)⟩⟩, ⟨.polynomial 32, [49, 48, 15], ⟨137, true, (337573/1000000)⟩⟩, ⟨.polynomial 48, [14, 41, 40], ⟨569, true, (57417/200000)⟩⟩, ⟨.polynomial 46, [22, 50, 5, 51, 19], ⟨236, true, (51807/500000)⟩⟩, ⟨.polynomial 33, [29, 24, 54, 53, 34], ⟨358, true, (28267/200000)⟩⟩, ⟨.polynomial 35, [60, 20, 59, 50, 8], ⟨245, true, (219009/1000000)⟩⟩]
def state51 : List Endpoint := [⟨245, true, (219009/1000000)⟩, ⟨358, true, (28267/200000)⟩, ⟨236, true, (51807/500000)⟩, ⟨569, true, (57417/200000)⟩, ⟨137, true, (337573/1000000)⟩, ⟨248, true, (322449/1000000)⟩, ⟨28, true, (311233/1000000)⟩, ⟨17, true, (48437/500000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 36, [55, 49, 1, 51, 38], ⟨345, true, (1259/10000)⟩⟩, ⟨.polynomial 37, [69, 56, 31, 26, 42], ⟨13, true, (5981/50000)⟩⟩, ⟨.polynomial 41, [2, 56, 23, 27, 62, 57, 38], ⟨256, true, (90757/500000)⟩⟩, ⟨.polynomial 44, [52, 7, 4, 51, 59, 50, 38], ⟨178, true, (34763/200000)⟩⟩, ⟨.polynomial 47, [6, 64, 15], ⟨234, true, (312561/1000000)⟩⟩, ⟨.polynomial 19, [7, 2, 15], ⟨235, true, (420437/1000000)⟩⟩, ⟨.polynomial 24, [1], ⟨123, true, (312561/1000000)⟩⟩, ⟨.polynomial 27, [6], ⟨135, false, (8741/10000)⟩⟩]
def state52 : List Endpoint := [⟨135, false, (8741/10000)⟩, ⟨123, true, (312561/1000000)⟩, ⟨235, true, (420437/1000000)⟩, ⟨234, true, (312561/1000000)⟩, ⟨178, true, (34763/200000)⟩, ⟨256, true, (90757/500000)⟩, ⟨13, true, (5981/50000)⟩, ⟨345, true, (1259/10000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨135, false, (8741/10000)⟩, ⟨123, true, (312561/1000000)⟩, ⟨235, true, (420437/1000000)⟩, ⟨178, true, (34763/200000)⟩, ⟨13, true, (5981/50000)⟩, ⟨569, true, (57417/200000)⟩, ⟨137, true, (337573/1000000)⟩, ⟨248, true, (322449/1000000)⟩, ⟨28, true, (311233/1000000)⟩, ⟨17, true, (48437/500000)⟩, ⟨237, true, (166959/500000)⟩, ⟨27, true, (210001/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨38, false, (270014904587/500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 4, 6, 11, 12, 13, 14, 15, 16, 20, 43, 50, 51, 54, 56, 60, 61, 62, 63, 64, 67, 68, 70, 71, 72, 73, 74, 75, 76] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [14, 22, 27, 11, 29, 2], ⟨357, true, (75103/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [15, 23, 28, 12, 5, 2, 1], ⟨137, false, (580223/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [15, 19, 27, 30, 11, 8, 5], ⟨167, true, (6063/40000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [1, 0, 21, 22, 4, 13], ⟨236, true, (103619/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [2, 1, 22, 23, 24, 3], ⟨356, true, (8457/62500)⟩⟩]
def state53 : List Endpoint := [⟨356, true, (8457/62500)⟩, ⟨236, true, (103619/1000000)⟩, ⟨167, true, (6063/40000)⟩, ⟨137, false, (580223/1000000)⟩, ⟨357, true, (75103/500000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10]), ((-311233/1000000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor3 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor4 : Polynomial := [(1,[2]), (-1,[1]), ((-420437/1000000),[])]
def factor5 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-322449/1000000),[])]
def factor6 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor7 : Polynomial := [((-347/500),[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])]
def factor8 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-103619/1000000),[])]
def factor10 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-57417/200000),[])]
def factor11 : Polynomial := [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2]), ((-8457/62500),[])]
def factor12 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-75103/500000),[])]
def factor13 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[4, 9]), (1,[0, 4]), (1,[8]), (-1,[0, 8]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor16 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[5]),(-1,[3])]
def factor18 : Polynomial := [(1,[2]),(-1,[4])]
def factor19 : Polynomial := [(1,[4]),(-1,[4,0]),(-93/250,[])]
namespace CoordinateRelation20
def rel : Relation := Relation.quad (2,3,8,4) [6] false
end CoordinateRelation20
def factor20 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]
namespace CoordinateRelation21
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
end CoordinateRelation21
def factor21 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), (-1,[2, 3]), (1,[1, 3])]
def factor22 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state53, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨28, true, (311233/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)
    change (((311233/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,8)) at he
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
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (420437/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((420437/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (322449/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((322449/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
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
  · have he := hb (⟨345, false, (153/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,5)) ≤ (((153/500):ℚ):ℝ) at he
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
  · have he := hb (⟨236, true, (103619/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((103619/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (57417/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((57417/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, true, (8457/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)
    change (((8457/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (75103/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((75103/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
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
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.simple_cap_costs.2
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (2,3,8,4) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation20.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation20.rel.index facts true).getD [] = (CoordinateRelation20.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation20.rel.terms) hs (by decide +kernel) hr
    unfold factor20
    norm_num [CoordinateRelation20.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation21.terms (by simpa [CoordinateRelation21.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation21.terms) hs (by decide +kernel) hr
    unfold factor21
    norm_num [CoordinateRelation21.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := p.projected_budgets.2.t3
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]

def terminalBox : Box := [((4611/31250),(35967/62500)), ((25541/200000),(455829/1000000)), ((274071/500000),(219063/250000)), ((532359/1000000),(437881/500000)), ((533837/1000000),(219063/250000)), ((532359/1000000),(437881/500000)), ((74353/200000),(370477/500000)), ((17303/125000),(114179/250000)), ((281693/1000000),(36303/50000)), ((25011/40000),(220/251)), ((718431/1000000),1), ((62119/500000),(506137/1000000)), ((25541/200000),(543057/1000000)), ((176643/250000),1)]

def box0 : Box := [((135903/1000000),(35971/62500)), ((125631/1000000),(455951/1000000)), ((136517/250000),(876377/1000000)), ((530897/1000000),(876161/1000000)), ((266391/500000),(219097/250000)), ((530897/1000000),(876161/1000000)), ((355181/1000000),(743163/1000000)), ((123841/1000000),(91777/200000)), ((279687/1000000),(72949/100000)), ((311903/500000),(220/251)), ((352141/500000),1), ((61937/500000),(253691/500000)), ((125631/1000000),(109859/200000)), ((88009/125000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(135903/1000000)⟩, ⟨1,1,true,(125631/1000000)⟩, ⟨2,12,true,(125631/1000000)⟩, ⟨3,11,true,(61937/500000)⟩, ⟨4,1,false,(455951/1000000)⟩, ⟨4,2,true,(136517/250000)⟩, ⟨5,11,false,(253691/500000)⟩, ⟨6,2,false,(876377/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((135903/1000000),(35971/62500)), ((125631/1000000),(455951/1000000)), ((136517/250000),(876377/1000000)), ((530897/1000000),(876161/1000000)), ((10657/20000),(219097/250000)), ((530897/1000000),(438063/500000)), ((355181/1000000),(741071/1000000)), ((138021/1000000),(91777/200000)), ((279687/1000000),(726181/1000000)), ((311903/500000),(220/251)), ((716391/1000000),1), ((61937/500000),(253691/500000)), ((125631/1000000),(108667/200000)), ((35213/50000),1)]
def cutGroup1 : List Cut := [⟨6,10,true,(716391/1000000)⟩, ⟨7,4,true,(10657/20000)⟩, ⟨8,5,false,(438063/500000)⟩, ⟨8,13,true,(35213/50000)⟩, ⟨9,7,true,(138021/1000000)⟩, ⟨10,12,false,(108667/200000)⟩, ⟨11,6,false,(741071/1000000)⟩, ⟨12,8,false,(726181/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((135903/1000000),(287763/500000)), ((125631/1000000),(455951/1000000)), ((136517/250000),(876377/1000000)), ((531027/1000000),(438063/500000)), ((10657/20000),(876377/1000000)), ((530897/1000000),(438063/500000)), ((184757/500000),(741071/1000000)), ((138021/1000000),(458329/1000000)), ((279809/1000000),(726181/1000000)), ((623897/1000000),(220/251)), ((716391/1000000),1), ((61937/500000),(253691/500000)), ((125631/1000000),(108667/200000)), ((35213/50000),1)]
def cutGroup2 : List Cut := [⟨13,9,true,(623897/1000000)⟩, ⟨14,8,true,(279809/1000000)⟩, ⟨15,7,false,(458329/1000000)⟩, ⟨16,6,true,(184757/500000)⟩, ⟨17,3,false,(438063/500000)⟩, ⟨18,4,false,(876377/1000000)⟩, ⟨19,0,false,(287763/500000)⟩, ⟨20,3,true,(531027/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((73423/500000),(287763/500000)), ((127523/1000000),(22797/50000)), ((13699/25000),(876377/1000000)), ((531027/1000000),(438063/500000)), ((10657/20000),(876377/1000000)), ((531027/1000000),(438063/500000)), ((184757/500000),(741071/1000000)), ((138021/1000000),(458329/1000000)), ((279809/1000000),(726181/1000000)), ((623897/1000000),(220/251)), ((716391/1000000),1), ((124189/1000000),(126637/250000)), ((127523/1000000),(108667/200000)), ((35213/50000),1)]
def cutGroup3 : List Cut := [⟨21,5,true,(531027/1000000)⟩, ⟨0,0,true,(73423/500000)⟩, ⟨1,1,true,(127523/1000000)⟩, ⟨2,12,true,(127523/1000000)⟩, ⟨3,11,true,(124189/1000000)⟩, ⟨4,1,false,(22797/50000)⟩, ⟨4,2,true,(13699/25000)⟩, ⟨5,11,false,(126637/250000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((73423/500000),(287763/500000)), ((127523/1000000),(22797/50000)), ((13699/25000),(5477/6250)), ((531027/1000000),(438063/500000)), ((106597/200000),(876377/1000000)), ((531027/1000000),(875811/1000000)), ((184757/500000),(148207/200000)), ((6919/50000),(458329/1000000)), ((279809/1000000),(726181/1000000)), ((623897/1000000),(220/251)), ((89773/125000),1), ((124189/1000000),(126637/250000)), ((127523/1000000),(108637/200000)), ((352693/500000),1)]
def cutGroup4 : List Cut := [⟨6,2,false,(5477/6250)⟩, ⟨6,10,true,(89773/125000)⟩, ⟨7,4,true,(106597/200000)⟩, ⟨8,5,false,(875811/1000000)⟩, ⟨8,13,true,(352693/500000)⟩, ⟨9,7,true,(6919/50000)⟩, ⟨10,12,false,(108637/200000)⟩, ⟨11,6,false,(148207/200000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((73423/500000),(287763/500000)), ((127523/1000000),(22797/50000)), ((13699/25000),(5477/6250)), ((531027/1000000),(875811/1000000)), ((106597/200000),(5477/6250)), ((531027/1000000),(875811/1000000)), ((14859/40000),(148207/200000)), ((6919/50000),(228519/500000)), ((139997/500000),(181541/250000)), ((624027/1000000),(220/251)), ((89773/125000),1), ((124199/1000000),(126637/250000)), ((127523/1000000),(108637/200000)), ((352693/500000),1)]
def cutGroup5 : List Cut := [⟨12,8,false,(181541/250000)⟩, ⟨13,9,true,(624027/1000000)⟩, ⟨14,8,true,(139997/500000)⟩, ⟨15,7,false,(228519/500000)⟩, ⟨16,6,true,(14859/40000)⟩, ⟨17,3,false,(875811/1000000)⟩, ⟨18,4,false,(5477/6250)⟩, ⟨22,11,true,(124199/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((73423/500000),(35967/62500)), ((127581/1000000),(22797/50000)), ((13699/25000),(438133/500000)), ((21291/40000),(54737/62500)), ((106597/200000),(438133/500000)), ((531027/1000000),(54737/62500)), ((14859/40000),(148207/200000)), ((6919/50000),(228519/500000)), ((139997/500000),(181541/250000)), ((624027/1000000),(220/251)), ((89773/125000),1), ((124199/1000000),(126637/250000)), ((127581/1000000),(108637/200000)), ((352693/500000),1)]
def cutGroup6 : List Cut := [⟨23,2,false,(438133/500000)⟩, ⟨24,4,false,(438133/500000)⟩, ⟨25,3,false,(54737/62500)⟩, ⟨26,5,false,(54737/62500)⟩, ⟨27,12,true,(127581/1000000)⟩, ⟨28,1,true,(127581/1000000)⟩, ⟨19,0,false,(35967/62500)⟩, ⟨20,3,true,(21291/40000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((4611/31250),(35967/62500)), ((25541/200000),(455829/1000000)), ((274071/500000),(438133/500000)), ((21291/40000),(54737/62500)), ((106597/200000),(438133/500000)), ((21291/40000),(54737/62500)), ((14859/40000),(148207/200000)), ((6919/50000),(228519/500000)), ((139997/500000),(181541/250000)), ((624027/1000000),(220/251)), ((89773/125000),1), ((62119/500000),(506137/1000000)), ((25541/200000),(108637/200000)), ((352693/500000),1)]
def cutGroup7 : List Cut := [⟨21,5,true,(21291/40000)⟩, ⟨0,0,true,(4611/31250)⟩, ⟨1,1,true,(25541/200000)⟩, ⟨2,12,true,(25541/200000)⟩, ⟨3,11,true,(62119/500000)⟩, ⟨4,1,false,(455829/1000000)⟩, ⟨4,2,true,(274071/500000)⟩, ⟨5,11,false,(506137/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((4611/31250),(35967/62500)), ((25541/200000),(455829/1000000)), ((274071/500000),(438133/500000)), ((21291/40000),(54737/62500)), ((533837/1000000),(438133/500000)), ((21291/40000),(437881/500000)), ((14859/40000),(370477/500000)), ((17303/125000),(228519/500000)), ((139997/500000),(36303/50000)), ((624027/1000000),(220/251)), ((718431/1000000),1), ((62119/500000),(506137/1000000)), ((25541/200000),(543057/1000000)), ((176643/250000),1)]
def cutGroup8 : List Cut := [⟨6,10,true,(718431/1000000)⟩, ⟨7,4,true,(533837/1000000)⟩, ⟨8,5,false,(437881/500000)⟩, ⟨8,13,true,(176643/250000)⟩, ⟨9,7,true,(17303/125000)⟩, ⟨10,12,false,(543057/1000000)⟩, ⟨11,6,false,(370477/500000)⟩, ⟨12,8,false,(36303/50000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((4611/31250),(35967/62500)), ((25541/200000),(455829/1000000)), ((274071/500000),(219063/250000)), ((532359/1000000),(437881/500000)), ((533837/1000000),(219063/250000)), ((21291/40000),(437881/500000)), ((74353/200000),(370477/500000)), ((17303/125000),(114179/250000)), ((281693/1000000),(36303/50000)), ((25011/40000),(220/251)), ((718431/1000000),1), ((62119/500000),(506137/1000000)), ((25541/200000),(543057/1000000)), ((176643/250000),1)]
def cutGroup9 : List Cut := [⟨13,9,true,(25011/40000)⟩, ⟨14,8,true,(281693/1000000)⟩, ⟨15,7,false,(114179/250000)⟩, ⟨16,6,true,(74353/200000)⟩, ⟨17,3,false,(437881/500000)⟩, ⟨23,2,false,(219063/250000)⟩, ⟨24,4,false,(219063/250000)⟩, ⟨20,3,true,(532359/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def cutGroup10 : List Cut := [⟨21,5,true,(532359/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state53, e.Holds (areaVars W)) :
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
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFQ hBPR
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
  have hkept36 := retain_endpoints hstate35 retainChecked36
  have hstate36 := replayWithCorners_sound hs hx hr hkept36 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hkept41 := retain_endpoints hstate40 retainChecked41
  have hstate41 := replayWithCorners_sound hs hx hr hkept41 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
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
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hkept53 := retain_endpoints hstate52 retainChecked53
  have hstate53 := replayWithCorners_sound hs hx hr hkept53 checked53
  exact coordinate_bounds p hbox hs hstate53


end Stage1

theorem bounds_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRpmmmp.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAPR
  have hbox := Stage0.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFQ hBPR
  exact Stage1.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFQ hBPR

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.BoundsRpmmmpmpm
